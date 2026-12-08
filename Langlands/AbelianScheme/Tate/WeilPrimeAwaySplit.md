# Splitting the rational Weil pairing along a homomorphism

Let \(A\) be an abelian scheme over a quasi-separated scheme \(S\), let
\(T\) be a test scheme over \(S\), and let \(p\) be prime. The dual
\(A^\vee\) is constructed from `HasDualScheme`, `DualSchemeGeometry`, and
an inverse Poincaré line bundle with its evaluation isomorphism. The
construction takes the tensor comparison, composition, unit coherence,
associativity, left unitor comparison, symmetry, and Picard-zero
pullback hypotheses of `WeilAlongHom0`, together with
`RelativeFiniteWeilTransitionStatement`.

The form along a rational homomorphism \(\lambda\colon A\to A^\vee\)
pairs \(x\) with \(T(\lambda)y\) under the Weil pairing between \(A\) and
its dual. `primeRationalWeilAlongHom0BilinearMap` uses the rational
\(p\)-adic Tate map. Its values lie in the rational \(p\)-adic
roots-of-unity twist of \(\Gamma(T,\mathcal O_T)\). An actual
homomorphism gives the form of `WeilRationalPrimeAlongHom`, and
a rational multiple of a homomorphism gives the same multiple of the
form.

The prime comparison follows from the projection theorem of
`WeilRationalPrime` and the naturality theorem of `RationalPrimeHom`. For
the away comparison, restriction of compatible torsion sections commutes
with applying a homomorphism at each retained order. The proof uses
tensor extensionality to pass to the rational Tate modules, then tensor
induction in the rational homomorphism. The restriction theorem of
`WeilRational` now identifies the away form. The adelic forms use a
`Global.RationalProfiniteIntegerAdeleComparison` and the associated
`Global.PrimeToRationalProfiniteIntegerAdeleComparison` indexed by that
same full comparison and by \(p\). The two projection formulas give
`rationalPrimeAwayEquiv_adelicWeilAlongHom0BilinearMap` by equality on
the projections of the twist splitting. Both coordinates retain the
normalization of the original Weil pairing.
