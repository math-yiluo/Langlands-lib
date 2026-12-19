# Proof of the unipotent change of variables

`Langlands.Endoscopy.Weighted.UnipotentPushforward.unipotentPushforward`
proves [`UnipotentPushforwardStatement`](UnipotentPushforward.md). The
pushforward of the normalized Haar measure of \(U(F)\) under
\(u \mapsto \mathrm{Ad}(u^{-1})Z - Z\) is
\(|\det(\mathrm{ad}\,Z|_{\mathfrak u})|^{-1}\) times the normalized Haar
measure of \(\mathfrak u\) (J.-L. Waldspurger, *À propos du lemme
fondamental pondéré tordu*, Math. Ann. 343 (2009), §4.4, p. 146).

## Proof

The theorem applies `unipotentPushforwardStatement_of_coordinates` of
[`UnipotentPushforwardChart`](UnipotentPushforwardChart.md) to
`unipotentBijection` ([`UnipotentBijectionProof`](UnipotentBijectionProof.md)),
the change of variables for triangular maps. It then supplies weighted
coordinates with their properties for every \(F\), \(G\), hyperspecial model
`M`, cocharacter \(\chi\), \(z\) and `hu`:

1. The model is smooth (`IntegralModel.isSmooth_of_reductive_localField`),
   so the coordinate ring of the dynamic unipotent group of the model is a
   polynomial ring over \(\mathcal O\) in homogeneous generators
   \(y_1,\dots,y_n\) of positive weights \(d_1,\dots,d_n\)
   (`IntegralModel.DynamicUnipotent.exists_coordinates`, from
   [`DynamicUnipotentCoordinates`](../../GroupScheme/IntegralModel/DynamicUnipotentCoordinates.md)).
2. `LocallyOfFiniteType G.X.hom` holds because \(G\) is smooth
   (`locallyOfFiniteType_of_isConnectedReductive`).
3. The coordinates are \(E\) = `subgroupCoordinates M χ hy` on \(U(F)\) and
   \(\ell\) = `lieCoordinates M χ hy` on \(\mathfrak u\)
   ([`UnipotentLieCoordinates`](UnipotentLieCoordinates.md)). They match the
   integral structures `M.integralPoints` and `RationalLie.lattice M`
   (`subgroupCoordinates_preimage_eq_lieCoordinates_preimage`).
4. Left translations are triangular in \(E\):
   `symm_mul_apply_add_of_mulEquiv` of
   [`UnipotentTriangularCoordinates`](../../GroupScheme/Dynamic/UnipotentTriangularCoordinates.md),
   with `subgroupMulEquiv` and `subgroupCoordinates_symm_apply`.
5. The map \(t \mapsto \mathrm{Ad}(t^{-1})Z - Z\) takes values in
   \(\mathfrak u\) (`smul_sub_mem_unipotentLie`). In coordinates it is
   \(v \mapsto\) `commVector M χ y z (E v)` (`lieCoordinates_symm_smul_sub`),
   which is continuous (`continuous_commVector`) and triangular with graded
   pieces \(\mathrm{ad}\,Z\) (`commVector_subgroupCoordinates_add`). The
   map \(\mathrm{ad}\,Z\) preserves the weight filtration
   (`lieCoordinates_symm_ad_eq_zero`). These four results are in
   [`UnipotentPushforwardTriangular`](UnipotentPushforwardTriangular.md).

The axioms of the proof are `propext`, `Classical.choice` and `Quot.sound`.
