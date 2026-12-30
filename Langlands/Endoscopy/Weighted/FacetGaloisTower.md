# Semilinear transport through a tower

In a tower \(F\subseteq l\subseteq K\) write \(H=G_l\), \(U=H_K\),
and \(T:U\simeq G_K\) for the canonical pullback comparison. Suppose
\(e\in\operatorname{Aut}_F(K)\) extends \(\sigma\in\operatorname{Aut}_F(l)\).
Use \(e\) as the structure map for the additional scalar extension \(K\to K\).

`GaloisTransport.exists_upper_iso` constructs an isomorphism
\(g:e^*U\simeq U\) by applying \(e^*T\), the tower comparison for
\(F\to K\xrightarrow{e}K\), and \(T^{-1}\) in succession. On rational
points the map \(\theta\) obtained by extension and application of \(g\)
intertwines the actions of \(\delta\) and \(e\delta e^{-1}\) for each
\(\delta\in\operatorname{Aut}_l(K)\). The latter automorphism fixes
\(l\) because \(e\) restricts to an automorphism of \(l\). On points
extended from \(l\), the map agrees with extension after \(\sigma\).
The same compatibility on extended Lie vectors holds for the differential
of \(g\) after coefficient extension.

## Proof and sources

The argument first treats any isomorphism between two groups over \(K\).
The commutative square defining transport along this isomorphism gives
corresponding squares for the maps
[`scalarExtensionPointMap` and `scalarExtensionLieMap`](../../Geometry/Building/UnramifiedDepth/Finite/ScalarExtensionMaps.md).
The proof then specializes the isomorphism to \(T\). For points, compose
with \(T\) and use `rationalExtend_map` from
[ScalarExtensionNaturality](../../GroupScheme/Rational/ScalarExtensionNaturality.md).
The equality of the scalar extension with conjugation follows by projecting
sections to \(G\) using `relativeRationalExtend_fst` and
[`rationalConjugate_fst`](../../Geometry/Building/TameDescent/UpperGroupComparison.md).
[`towerBaseChangeIso_conjugate`](../../GroupScheme/GeometricComponentFieldBaseChange.md)
and `relativeRationalExtend_conjugate_of_commutes` give the two asserted
compatibilities.

For Lie vectors, `relativeLieExtend_projection` and
`genericLieCoefficientAction_projection` give the projection formulas in
[LieGalois](../../Geometry/Building/UnramifiedDepth/Finite/LieGalois.md).
In the Lie kernel of \(G\), the tower isomorphism just composes the two
pullback projections on dual-number points. Naturality of
`Lie.kernelBaseChangeLinearEquiv` therefore identifies relative extension
with the coefficient map on this kernel. Taking the extending field map
to be \(e\) gives `self_lie`. After applying the bijective differential
of \(T\), the required formula follows by
[`GenericLie.baseChangeMap_target`](../../Geometry/Building/UnramifiedDepth/Finite/LieTower.md)
and `relativeLieExtend_coefficientAction`.
