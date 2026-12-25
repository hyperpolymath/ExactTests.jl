# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
using ExactTests
using Test

# An independent reference that uses no binomial coefficient and no formula: of the
# m + n units, the first m are row 1. Enumerate every way to put k units in column 1
# and count the units of row 1 that land there.
function enumerate_first_cell(m, n, k)
    counts = Dict{Int,Int}()
    row1 = (1 << m) - 1
    for chosen = 0:((1<<(m+n))-1)
        count_ones(chosen) == k || continue
        a = count_ones(chosen & row1)
        counts[a] = get(counts, a, 0) + 1
    end
    return counts
end

@testset "ExactTests" begin
    @testset "published values" begin
        # Fisher (1935), The Design of Experiments: the lady tasting tea. Eight cups,
        # four of each kind. All four right: 1/70. Three or more right: 17/70.
        @test fisher_exact_pvalue(4, 0, 0, 4; alternative = :greater) == 1 // 70
        @test fisher_exact_pvalue(3, 1, 1, 3; alternative = :greater) == 17 // 70
        @test fisher_exact_pvalue(3, 1, 1, 3) == 34 // 70
        @test [hypergeometric_pmf(4, 4, 4, a) for a = 0:4] == [1, 16, 36, 16, 1] .// 70
        # Fisher's twin convictions table, also an example in R's ?fisher.test, which
        # prints 0.0004652 for alternative = "less" and 0.0005367 two-sided.
        p = fisher_exact_pvalue(2, 15, 10, 3; alternative = :less)
        @test p == 619 // 1330665
        @test round(Float64(p); sigdigits = 4) == 0.0004652
        @test round(Float64(fisher_exact_pvalue(2, 15, 10, 3)); sigdigits = 4) == 0.0005367
    end

    @testset "agrees with brute-force enumeration" begin
        for m = 0:5, n = 0:5, k = 0:(m+n)
            counts = enumerate_first_cell(m, n, k)
            total = sum(values(counts))
            for a = 0:(k+1)
                @test hypergeometric_pmf(m, n, k, a) == get(counts, a, 0) // total
            end
            for x in keys(counts)
                cells = (x, m - x, k - x, n - (k - x))
                tail(keep) = sum(w for (a, w) in counts if keep(a, w)) // total
                @test fisher_exact_pvalue(cells...; alternative = :less) ==
                      tail((a, w) -> a <= x)
                @test fisher_exact_pvalue(cells...; alternative = :greater) ==
                      tail((a, w) -> a >= x)
                @test fisher_exact_pvalue(cells...; tolerance = 0) ==
                      tail((a, w) -> w <= counts[x])
            end
        end
    end

    @testset "what the Agda proofs state" begin
        # The reject control TailIsTotal.agda: this p-value is 1/2, not 1.
        @test fisher_exact_pvalue(0, 1, 1, 0; alternative = :less) == 1 // 2
        for (a, b, c, d) in ((0, 0, 0, 0), (7, 2, 3, 9), (0, 12, 5, 30), (40, 60, 55, 45))
            m, n, k = a + b, c + d, a + c
            @test sum(hypergeometric_pmf(m, n, k, i) for i = 0:k) == 1          # weights-sum
            for alternative in (:two_sided, :less, :greater)
                @test 0 < fisher_exact_pvalue(a, b, c, d; alternative) <= 1     # p-bounds
            end
            ps = [
                fisher_exact_pvalue(a, b, c, d; tolerance = t) for
                t in (0, 1 // 10^7, 1 // 2, 5, 10^6)
            ]
            @test issorted(ps)                                                  # two-sided-mono
        end
    end

    @testset "the two-sided tolerance is inclusive and relative" begin
        # Weights 1, 16, 36, 16, 1 with 16 observed: 36 is kept exactly when
        # 36 ≤ 16 · (1 + t), that is t ≥ 5/4.
        @test fisher_exact_pvalue(3, 1, 1, 3; tolerance = 5 // 4) == 1
        @test fisher_exact_pvalue(3, 1, 1, 3; tolerance = 5 // 4 - 1 // 10^9) == 34 // 70
    end

    @testset "table layout" begin
        @test fisher_exact_pvalue([2 15; 10 3]; alternative = :less) == 619 // 1330665
        # Transposing keeps cell (1,1); swapping the columns swaps the one-sided tests.
        for alternative in (:two_sided, :less, :greater)
            @test fisher_exact_pvalue(7, 2, 3, 9; alternative) ==
                  fisher_exact_pvalue(7, 3, 2, 9; alternative)
        end
        @test fisher_exact_pvalue(7, 2, 3, 9; alternative = :less) ==
              fisher_exact_pvalue(2, 7, 9, 3; alternative = :greater)
    end

    @testset "no overflow, exact result type" begin
        big_cell = typemax(Int)
        @test hypergeometric_pmf(big_cell, big_cell, 1, 1) == 1 // 2
        @test fisher_exact_pvalue(1, big_cell, 0, big_cell; alternative = :greater) ==
              (big(big_cell) + 1) // (2 * big(big_cell) + 1)
        @test fisher_exact_pvalue(Int8(100), Int8(100), Int8(100), Int8(100)) == 1
        @test fisher_exact_pvalue(3, 1, 1, 3) isa Rational{BigInt}
        @test hypergeometric_pmf(4, 4, 4, 9) isa Rational{BigInt}
    end

    @testset "refusals" begin
        @test_throws ArgumentError fisher_exact_pvalue(-1, 1, 1, 1)
        @test_throws ArgumentError fisher_exact_pvalue(true, 1, 1, 1)
        @test_throws ArgumentError fisher_exact_pvalue(1, 1, 1, 1; alternative = :both)
        @test_throws ArgumentError fisher_exact_pvalue(1, 1, 1, 1; tolerance = -1 // 2)
        @test_throws ArgumentError fisher_exact_pvalue(1, 1, 1, 1; tolerance = 1 // 0)
        @test_throws TypeError fisher_exact_pvalue(1, 1, 1, 1; tolerance = 1.0e-7)
        @test_throws MethodError fisher_exact_pvalue(1.0, 1, 1, 1)
        @test_throws DimensionMismatch fisher_exact_pvalue([1 2 3; 4 5 6])
        @test_throws ArgumentError hypergeometric_pmf(1, 1, 3, 1)
        @test_throws ArgumentError hypergeometric_pmf(1, 1, 1, -1)
    end
end
