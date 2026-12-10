# Harris regular semisimple points are regular in the identity component

`Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentRegular`

## Result

Let `G = D.rationalInvolution.Points ℝ` be the real points of the Harris similitude group,
`G⁰` its identity component and `R° = (harrisSimilitude D C).identityComponent` the linear real
reductive structure on `G⁰`. The group `⁰G°` of `R°` is the multiplier-one group `H = ker ν`
through `harrisIdentityComponentZeroGroupEquiv` (module
`Langlands.Representation.RealReductive.Bridge.SimilitudeIdentityComponent`).

`isRegular_harrisIdentityComponent_of_isRegularSemisimple`: if `g ∈ H` is regular semisimple in
the Harris sense, that is, the matrix `pointMatrices D C g τ` has `n` distinct eigenvalues at every
real place `τ` (`KottwitzReal.IsRegularSemisimple D C`), then the corresponding point of
`⁰G° ⊆ G⁰` is regular for `R°`: its Weyl discriminant (`RealReductiveGroup.weylDiscriminant`) is
nonzero.

The Weyl discriminant follows Wallach, *Real Reductive Groups I* (1988), §2.4.4, and Knapp,
*Representation Theory of Semisimple Groups* (1986), §V.4, as in
`Langlands.Representation.RealReductive.Regular`. `D_j(y)` is the coefficient of `t^j` in
`det((t + 1) I - Ad y)` on the Lie algebra, and the discriminant is the coefficient at the least
index `ℓ` for which `D_ℓ` is nonzero somewhere on the identity component. `HarrisIdentityComponentDescentStatement` defines
`HarrisIdentityComponentTransferStatement`. Its proof in `HarrisIdentityComponentTransfer`
uses the regularity comparison for the two notions of regular character function.

## Proof

### Regularity from minimal multiplicity

`isRegular_of_rootMultiplicity_le` holds for any linear real reductive group `R`. Let
`m(y)` be the multiplicity of the eigenvalue `1` of `Ad y`, the root multiplicity of `1` in the
characteristic polynomial of `Ad y`. By `Polynomial.rootMultiplicity_eq_natTrailingDegree`,
`m(y)` is the trailing degree of `q_y = charpoly(Ad y)(t + 1)`, so `D_j(y)`, the `j`-th
coefficient of `q_y`, vanishes for `j < m(y)` and is the nonzero trailing coefficient for
`j = m(y)` (`q_y` is monic). Suppose `x` lies in the identity component and `m(x) ≤ m(y)` for every
`y` in the identity component. Then `m(x)` is the least index occurring on the identity component
(`Nat.find_eq_iff`), so the Weyl discriminant of `x` is `D_{m(x)}(x) ≠ 0`.

### The multiplicity on `R°`

For `y ∈ G⁰`, `rootMultiplicity_identityComponent_adjoint` computes `m(y)` for `R°` in
four steps.

1. `charpoly_identityComponent_adjoint`: the Lie algebras of `R°` and of
   `R = harrisSimilitude D C` are the same subalgebra of `(ℝ ⊗[ℚ] A) × ℝ`
   (`RealReductiveGroup.identityComponent_lieAlgebra`). `Ad y` is conjugation by `y` on both
   (`RealReductiveGroup.coe_adjoint_apply`), so the two characteristic polynomials agree.
2. `charpoly_harrisSimilitude_adjoint`: the graph map `harrisSimilitudeRealLieEquiv` from the
   Harris real Lie algebra `D.realLieAlgebra` intertwines `D.realAdjoint g` with `Ad g`
   (`harrisSimilitudeRealLieEquiv_realAdjoint`).
3. `rootMultiplicity_realAdjoint`: the root multiplicity of `1` does not change under the map
   `ℝ → ℂ` (`Polynomial.eq_rootMultiplicity_map`). The complexified characteristic polynomial is
   that of the base change (`LinearMap.charpoly_baseChange`), which is `D.complexAdjoint g`. The
   chart `D.complexLieChartEquiv C` onto `HarrisLieAlgebra n I = ℂ × ∏_τ M_n(ℂ)` carries
   `D.complexAdjoint g` to `harrisAd` of the matrices of `g`
   (`complexLieChartEquiv_complexAdjoint`).
4. `rootMultiplicity_harrisAd`: `harrisAd h` is the conjugation `X ↦ U X U⁻¹` by the unit
   `U = (1, u)` of `ℂ × ∏_τ M_n(ℂ)`, where `u` is the matrix tuple of `h`. Its generalized
   `1`-eigenspace is the generalized `0`-eigenspace of `ad U` (`maxGenEigenspace_conj_one_eq`).
   The dimensions are the root multiplicity (`LinearMap.finrank_maxGenEigenspace_eq`) and the
   trailing degree of `charpoly(ad U)` (`LinearMap.finrank_maxGenEigenspace_zero_eq`).

`natTrailingDegree_charpoly_adjointEndomorphism_harrisLieAlgebra` writes `ad (c, X)` on
`ℂ × ∏_τ M_n(ℂ)` as the product map of `ad c` and `ad X` (`LinearMap.charpoly_prodMap`), so the
trailing degrees add. For `U = (1, u)` with `u = pointMatrices D C y` this gives

`m(y) = κ + N(pointMatrices D C y)`,

where `κ` is the trailing degree of `charpoly(ad 1)` on `ℂ` and `N(X)` is the trailing degree of
`charpoly(ad X)` on `∏_τ M_n(ℂ)`, that is, the multiplicity of the eigenvalue `0` of `ad X`.

### Regular semisimple points

Let `g ∈ H` be regular semisimple. A point of multiplier one is its own norm-one representative
(`normalized_val_eq_of_mem_ker`), so `natTrailingDegree_adjoint_normalized` gives
`N(pointMatrices D C g) = lieAlgebraRank ℂ (∏_τ M_n(ℂ))`. Every `X` has `lieAlgebraRank ≤ N(X)`
(`lieAlgebraRank_le`). Hence `m(g) ≤ m(y)` for every `y ∈ G⁰`. `G⁰` is connected
(`isPreconnected_connectedComponent`), so every point of `G⁰` lies in its identity component,
and `isRegular_of_rootMultiplicity_le` concludes.

## Sources

- N. Wallach, *Real Reductive Groups I*, Academic Press (1988),
  `wallach-1988-real-reductive-groups-i`, §2.4.4: the coefficients `D_j` and regular elements.
- A. W. Knapp, *Representation Theory of Semisimple Groups* (1986),
  `knapp-1986-representation-theory-semisimple-groups`, §V.4: regular elements of a connected
  group.
