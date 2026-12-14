# Comparison of factored finite geometric expansions

The geometric argument of Flicker and Kazhdan, *Metaplectic correspondence* (1986), §18, uses the matching of orbital integrals to compare traces. This module derives a sufficient criterion for equality of two finite expansions in the conventions of `kpTrace_finite_comparison`, with the same coefficient character as the chosen `KPTraceCoverData`.

For $x$ rational with $x^n$ regular semisimple, `HasOrbitFactorization` expresses a pair of complex numbers using prescribed local functions, prescribed factors at infinity, and a common complex scalar. The finite factors are the orbital integrals at the root and at its twisted star image with a common regular right-invariant measure on each centralizer quotient. The finite set can depend on $x$ and must contain both finite Weyl supports.

`good_iff` applies `kpGoodRegularSupport` to the rational criterion `good_rational_iff_central_mul_pow` and identifies the rational central scalars by `kpTraceRationalCentralScalars_eq`. Thus a rational regular elliptic element is good precisely when it is a central scalar times a regular elliptic power, with the scalar in the specified subgroup.

`compare_expansions` assumes the two finite regular elliptic expansions, compatible measures under projection, anti-genuineness of the covered test, `HasFiniteMatching`, and the corresponding weighted matching at infinity. It also assumes control of the support of the full linear average by one pointwise factor, and `HasOrbitFactorization` for the projected covered and linear integrals at every regular elliptic power and every compatible system of geometric measures.

The proof uses `HasFiniteMatching.exceptional` for the roots with exceptional power. For a regular elliptic power, `good_iff` applies with scalar one. `HasFiniteMatching.product` gives equality of the two products, which survives multiplication by their common scalar. These facts supply the hypotheses of `kpTrace_finite_comparison`. The argument does not construct the expansions or the orbital factorizations.
