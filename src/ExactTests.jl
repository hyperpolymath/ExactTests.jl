# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
#
# Exact tests on 2×2 tables, in exact arithmetic. The definitions follow
# proofs/agda/ExactTests/Hypergeometric.agda and FisherExact.agda: integer weights
# and an integer total, with one Rational{BigInt} formed at the end.
module ExactTests

include("hypergeometric.jl")
include("fisher_exact.jl")

export hypergeometric_pmf, fisher_exact_pvalue

end # module ExactTests
