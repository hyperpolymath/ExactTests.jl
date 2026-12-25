# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
#
# Fisher's exact test on a 2×2 table (FisherExact.agda). The p-value is tail / total,
# where the tail is the summed weight of the tables the alternative keeps:
#
#   less       a ≤ x
#   greater    x ≤ a
#   two_sided  weight(a) · d ≤ weight(x) · (d + e), for a relative tolerance e/d

# R's relErr = 1 + 10^-7, which is rD and e = 1 in FisherExact.agda.
const R_TOLERANCE = 1 // 10_000_000

"""
    fisher_exact_pvalue(a, b, c, d; alternative = :two_sided, tolerance = 1//10^7)
    fisher_exact_pvalue(table; ...)

The exact p-value of Fisher's test on the 2×2 table `[a b; c d]`, as a
`Rational{BigInt}`.

`alternative` is about cell `a`, given the margins, as in R's `fisher.test`:

- `:less` sums the tables whose first cell is at most `a`;
- `:greater` sums the tables whose first cell is at least `a`;
- `:two_sided` sums the tables no more probable than the observed one, up to the
  relative `tolerance`. The default is R's. It must be a non-negative integer or
  rational, and is ignored by the one-sided alternatives.

Cells must be non-negative integers; anything else throws. The p-value is always in
(0, 1]. No odds ratio or confidence interval is computed.

```jldoctest
julia> using ExactTests

julia> fisher_exact_pvalue(3, 1, 1, 3; alternative = :greater)
17//70
```
"""
function fisher_exact_pvalue(
    a::Integer,
    b::Integer,
    c::Integer,
    d::Integer;
    alternative::Symbol = :two_sided,
    tolerance::Union{Integer,Rational} = R_TOLERANCE,
)
    alternative in (:two_sided, :less, :greater) || throw(
        ArgumentError(
            "alternative must be :two_sided, :less or :greater, got :$alternative",
        ),
    )
    0 <= tolerance && isfinite(tolerance) ||
        throw(ArgumentError("tolerance must be finite and non-negative, got $tolerance"))
    x, x12, x21, x22 = _count(:a, a), _count(:b, b), _count(:c, c), _count(:d, d)
    m, n, k = x + x12, x21 + x22, x + x21

    te, td = big(numerator(tolerance)), big(denominator(tolerance))
    limit = _weight(m, n, k, x) * (td + te)
    tail = big(0)
    for i in _support(m, n, k)
        w = _weight(m, n, k, i)
        kept =
            alternative === :less ? i <= x :
            alternative === :greater ? x <= i : w * td <= limit
        kept && (tail += w)
    end
    return tail // _total(m, n, k)
end

function fisher_exact_pvalue(table::AbstractMatrix{<:Integer}; kwargs...)
    size(table) == (2, 2) ||
        throw(DimensionMismatch("the table must be 2×2, got $(join(size(table), "×"))"))
    (a, c, b, d) = table
    return fisher_exact_pvalue(a, b, c, d; kwargs...)
end
