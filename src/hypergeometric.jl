# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
#
# The law of cell (1,1) of a 2×2 table with fixed margins (Hypergeometric.agda):
#
#                 col 1     col 2
#        row 1      a       m − a      | m
#        row 2    k − a   n − (k − a)  | n
#                   k                  | m + n

# Every count becomes a BigInt before any arithmetic, so no sum or product can wrap.
function _count(name::Symbol, value::Integer)
    value isa Bool && throw(ArgumentError("$name must be a count, not a Bool"))
    value >= 0 || throw(ArgumentError("$name must be non-negative, got $value"))
    return BigInt(value)
end

# C(m, a) · C(n, k − a). Zero when a cell of the table would be negative.
function _weight(m::BigInt, n::BigInt, k::BigInt, a::BigInt)
    (0 <= a <= m && 0 <= k - a <= n) || return big(0)
    return binomial(m, a) * binomial(n, k - a)
end

_total(m::BigInt, n::BigInt, k::BigInt) = binomial(m + n, k)

# The values of a for which every cell is non-negative.
_support(m::BigInt, n::BigInt, k::BigInt) = max(big(0), k - n):min(m, k)

"""
    hypergeometric_pmf(m, n, k, a) -> Rational{BigInt}

The exact probability that cell (1,1) of a 2×2 table equals `a`, given row totals `m`
and `n` and first column total `k`:

    C(m, a) · C(n, k − a) / C(m + n, k)

It is zero when `a` would make another cell negative. The arguments must be
non-negative integers with `k ≤ m + n`; anything else throws an `ArgumentError`.

```jldoctest
julia> using ExactTests

julia> hypergeometric_pmf(4, 4, 4, 3)
8//35
```
"""
function hypergeometric_pmf(m::Integer, n::Integer, k::Integer, a::Integer)
    M, N, K, A = _count(:m, m), _count(:n, n), _count(:k, k), _count(:a, a)
    K <= M + N || throw(ArgumentError("k must be at most m + n = $(M + N), got $k"))
    return _weight(M, N, K, A) // _total(M, N, K)
end
