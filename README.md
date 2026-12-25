# ExactTests.jl

Fisher's exact test on a 2×2 table, computed exactly. P-values are
`Rational{BigInt}`, so nothing is rounded.

## What exists

| Function | Returns |
|---|---|
| `fisher_exact_pvalue(a, b, c, d)` or `fisher_exact_pvalue([a b; c d])` | the p-value; `alternative` is `:two_sided` (default), `:less` or `:greater` |
| `hypergeometric_pmf(m, n, k, a)` | the probability that cell (1,1) is `a`, given row totals `m` and `n` and first column total `k` |

```julia
julia> using ExactTests

julia> fisher_exact_pvalue(3, 1, 1, 3; alternative = :greater)
17//70

julia> fisher_exact_pvalue([2 15; 10 3]; alternative = :less)
619//1330665

julia> hypergeometric_pmf(4, 4, 4, 3)
8//35
```

The two-sided test sums every table no more probable than the observed one, with the
relative tolerance R's `fisher.test` uses (`1//10^7`). Pass `tolerance = 0` for the
strict rule.

Counts must be non-negative integers. Floats, `Bool`s and negative values are refused.

## What does not exist

- An exact binomial test.
- Tables larger than 2×2.
- Odds ratios and confidence intervals.

## Install

The package is not in the General registry, and has no version tag.

```julia
using Pkg; Pkg.add(url = "https://github.com/hyperpolymath/ExactTests.jl")
```

## Tests

```sh
julia --project -e 'using Pkg; Pkg.test()'
```

The tests check published values, and compare every table with row totals up to 5
against a count of all possible arrangements that uses no binomial coefficient.

## Proofs

`proofs/` holds Agda proofs (`--safe --without-K`) about the same definitions:

- the weights of all tables with fixed margins sum to the total;
- the p-value is in (0, 1] for each alternative;
- a larger two-sided tolerance never gives a smaller p-value.

The proofs are about the Agda definitions. The Julia code is written to match them and
the tests check the same statements on examples, but no proof covers the Julia code
itself.
