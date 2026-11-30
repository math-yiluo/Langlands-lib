# Comparing positive subgroups of two models with the same integral points

The module `Langlands.BruhatTits.IntegralModels.PositivePointsComparison` compares two
relative-component model data `D₁`, `D₂ : RelativeComponentModelData 𝒪[F] F G` of one group
scheme `G` over a nonarchimedean local field `F`, with special-fibre quotient data
`Q₁ : SpecialFibreQuotientData D₁` and `Q₂ : SpecialFibreQuotientData D₂`. Write `p` for the
residue characteristic `ringChar 𝓀[F]`, `G^0(𝒪)` for the neutral integral points
`D.neutral.integralPoints`, `G(F)^{0+}` for `Q.positivePoints` and `Gred(𝓀)` for the
residue-field points `rationalPoints Q.quotient`.

## Results

Section `Commutative` works over a local domain `R` with fraction field `K`.

- `SpecialFibreQuotientData.isTorus_quotient_of_isCommMonObj`: if `G` is commutative and
  `Q` is a reductive quotient (`Q.IsReductiveQuotient`), then `Q.quotient` is a torus.

Section `LocalField` works over `𝒪[F]`.

- `SpecialFibreQuotientData.eq_bot_of_isPGroup_of_isCommMonObj`: if `G` is commutative and
  `Q` is a reductive quotient, every `p`-subgroup of `Gred(𝓀)` is trivial.
- `SpecialFibreQuotientData.positivePoints_le_of_forall_isPGroup`: assume `G` is affine and
  locally of finite type, the radical of `Q₁` is unipotent, `Q₂.projection` is an fppf
  quotient by the radical of `Q₂`, `D₁.neutral.integralPoints ≤ D₂.neutral.integralPoints`,
  and every `p`-subgroup of the points of `Q₂.quotient` is trivial. Then
  `Q₁.positivePoints ≤ Q₂.positivePoints`.
- `SpecialFibreQuotientData.positivePoints_eq_of_forall_isPGroup`: if both quotients are
  reductive, the neutral integral points of `D₁` and `D₂` are equal, and neither group of
  residue-field points has a nontrivial `p`-subgroup, then
  `Q₁.positivePoints = Q₂.positivePoints`.
- `SpecialFibreQuotientData.card_quotientPoints_eq_of_forall_isPGroup`: under the same
  hypotheses, `Nat.card (rationalPoints Q₁.quotient) = Nat.card (rationalPoints Q₂.quotient)`.

## Proofs

`isTorus_quotient_of_isCommMonObj`. The model group of `D.neutral` is commutative by
`IntegralModel.isCommMonObj_group` (module
`Langlands.GroupScheme.IntegralModel.GenericCommutativity`), hence so is its special fibre, a
base change. The projection `Q.projection` is flat, surjective and locally of finite
presentation (from the fppf-quotient clause of `Q.IsReductiveQuotient`), so its target is a
quotient of a commutative group scheme and `isSolvableGroupScheme_of_commutative` (applied to
`commGroupSchemeTargetOfFppfHom Q.projection`) shows that `Q.quotient` is solvable. A solvable
connected reductive group is a torus (`IsConnectedReductive.isTorus_of_isSolvableGroupScheme`).

`eq_bot_of_isPGroup_of_isCommMonObj`. `Q.quotient` is affine, `p` is prime and `𝓀[F]` has
characteristic `p`; the Library's `eq_bot_of_isPGroup_of_isTorus` says that the points of a
torus over a field of characteristic `p` have no nontrivial `p`-subgroup.

`positivePoints_le_of_forall_isPGroup`. Give `G(F)` the canonical topology
`rationalPointTopology F G.X`. The positive subgroup of `Q₁` is pro-`p`
(`Q₁.localField_isProP_positivePoints`) and lies in `G^0(𝒪)` of `D₁`
(`positivePoints_le_integralPoints`), hence in `G^0(𝒪)` of `D₂`. Let
`f : G(F)^{0+}(Q₁) → Gred(𝓀)(Q₂)` be the inclusion followed by the reduction map
`Q₂.parahoricReduction`. Its kernel is open, the preimage of the open kernel of the reduction
(`Q₂.localField_isOpen_ker_parahoricReduction`), so the quotient by it is a `p`-group
(`IsProPSubgroup.isPGroup` for an open normal subgroup). Hence the range of `f`, isomorphic
to that quotient (`QuotientGroup.quotientKerEquivRange`), is a `p`-group, hence trivial by
hypothesis. So every element of `G(F)^{0+}(Q₁)` lies in the kernel
of the reduction of `Q₂`, which is `G(F)^{0+}(Q₂)` (`Q₂.ker_parahoricReduction`, using the
fppf-quotient hypothesis).

`positivePoints_eq_of_forall_isPGroup` applies the previous result in both directions.
`card_quotientPoints_eq_of_forall_isPGroup` rewrites each cardinality as the index of
`G(F)^{0+}` in `G^0(𝒪)` (`localField_index_positivePoints_subgroupOf`) and uses the two
equalities.

## Provenance

This is an internal comparison argument of the Library. Its use is to compute the finite
reductive quotients of a model of a torus from one explicit model with the same integral
points: a torus over a finite field of characteristic `p` has no nontrivial `p`-subgroup in its
points, while the positive subgroup `G(F)^{0+}` is pro-`p`, so `G(F)^{0+}` is determined by
`G^0(𝒪)` alone.
