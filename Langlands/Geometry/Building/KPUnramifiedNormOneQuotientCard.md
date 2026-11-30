# The finite reductive quotient of an unramified norm-one torus

The module `Langlands.Geometry.Building.KPUnramifiedNormOneQuotientCard` proves one theorem.

- `Langlands.Geometry.Building.KPBuildingDatum.card_finiteReductiveQuotientGroup_of_unramifiedNormOne`:
  let `F` be a nonarchimedean local field, `E` an intermediate field of `SeparableClosure F`
  over `F` with `h2 : Module.finrank F E = 2` and
  `hE : LocalGalois.Separable.ArithmeticUnramified F E`, and
  `T = WeilGm.normOne (CommRingCat.of F) E`. Let `D : KPBuildingDatum T` with
  `hD : D.SatisfiesGroupAxioms`, and assume
  `hT0 : D.base.centralizerZero.map (rationalPoints.map D.base.centralizer.j) = ⊤`, that is,
  `T(F)^0 = T(F)`. Then for every facet `x`,
  `Nat.card (D.finiteReductiveQuotientGroup x hD) = Nat.card 𝓀[F] + 1`.

The arguments are in the order `h2 hE D hD hT0 x`. The hypothesis `hT0` does not depend on
`D`'s axioms; for the unramified norm-one torus it is
`ParahoricBuildingData.normOne_centralizerZero_map_eq_top_of_unramified` of
`Langlands.Geometry.Building.KPNormOneKottwitzQuotient`, and the two are combined in
`Langlands.Geometry.Building.KPUnramifiedNormOneTorusProof`.

## Proof

`E/F` is separable (`Algebra.isSeparable_tower_bot_of_isSeparable`), so `T` is a torus
(`WeilGm.normOne_isTorus_of_finite_separable`), hence commutative, and it is affine.

The finite group `D.finiteReductiveQuotientGroup x hD` is the group of residue-field points
of the quotient `D.quotients.quotient x`, a reductive quotient of the neutral special fibre of
the model data at `x` (`hD.reductiveQuotients.facets.reductive_quotients x`). The module
`Langlands.BruhatTits.IntegralModels.UnramifiedNormOneModel` gives standard data `D'`, `Q'`
(`UnramifiedNormOne.exists_quotientData`): `Q'` is a reductive quotient,
`D'.neutral.integralPoints = ⊤`, and `Q'` has `q + 1` residue-field points.

`SpecialFibreQuotientData.card_quotientPoints_eq_of_forall_isPGroup` (module
`Langlands.BruhatTits.IntegralModels.PositivePointsComparison`) shows that the two quotients
have the same number of points, given:

- equal neutral integral points: at `x` they are `T(F)^0` by `KPBuildingDatum.parahoric_eq_of_isTorus`
  (module `Langlands.Geometry.Building.KPTorusBuildingProof`), which is `⊤` by `hT0`, and those
  of `D'` are `⊤`;
- no nontrivial `p`-subgroup in either group of residue-field points, `p` the residue
  characteristic: both are reductive quotients of models of the commutative group `T`, so
  `SpecialFibreQuotientData.eq_bot_of_isPGroup_of_isCommMonObj` applies to both.

## Provenance

The count `q + 1 = (q² - 1)/(q - 1)` is that of the norm-one torus of `𝔽_{q²}/𝔽_q`, the special
fibre of the norm-one model of `𝒪_E`, as recorded in the Markdown of
`Langlands.Geometry.Building.KPTorusRegressionStatement` (derived, not quoted from
Kaletha–Prasad). The proof does not identify the model of `D` at `x` with the standard model:
it uses only that both have neutral integral points `T(F)`, that their positive subgroups are
pro-`p`, and that their reductive quotients are tori, which have no `p`-torsion points over a
finite field of characteristic `p`.
