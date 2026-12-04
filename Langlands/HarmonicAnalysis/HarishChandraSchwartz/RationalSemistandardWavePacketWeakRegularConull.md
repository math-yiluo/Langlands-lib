# Regularity at the trivial parameter on almost every orbit representative

This module proves the almost-everywhere regularity used in the identification
of the right limit in Waldspurger, *La formule de Plancherel pour les groupes
p-adiques*, VI.4.1(ii), printed pp. 311–313. There the intertwining operators
are evaluated at the trivial unramified parameter for almost every point of the
orbit of discrete series. This uses the fact that the poles of a rational
operator family lie on a closed negligible subset of the unitary parameter
group, transported along the twisting chart of the orbit.

## Character charts

`characterRestrictEquiv` is `SourceDensity.characterRestrict`, restriction along
the isomorphism of the chosen Levi model with the parameter scheme of the
presenting cocharacter, as an isomorphism of topological groups. Its inverse
restricts along the inverse scheme isomorphism and then applies the unitary
coordinate homeomorphism of the model. The two inverse laws follow from the
scheme isomorphism laws on rational points.

`unitaryConjugateEquiv` is the Library transport `rationalUnitaryCharacterIso`
through `parameterConjugationIso`, the identification of the parameter schemes
of `χ` and of its conjugate by `g`. Its underlying map is definitionally
`ActualConjugateLeviV3.unitaryConjugateParameter` (`unitaryConjugateEquiv_apply`).

`twistEquivOfEqOne` identifies a twist by the trivial character with the
original smooth representation through the identity linear map.

## Transport of regularity

`RegularRepresentative C n hi A` states that the conjugated inducing object of a
representative `A` has three continuations: one of the forward compact operator
from the opposite parabolic to the target parabolic, and one of each operator of
the dual round trip on the smooth dual. The first is regular at the trivial
conjugated parameter `z` and the other two at `z⁻¹`. `trivialParameter_eq_one`
proves `z = 1`.

`regularRepresentative_of_twistEquiv` takes an equivalence between the twist of
the conjugated inducing object of `A₀` by `τ` and that of `A`. It moves
continuations on `A₀` regular at `τ` and `τ⁻¹` to continuations on `A` with
`DynamicCommonLeviCompact.compactContinuation_baseChange`. The dual equivalence
is `dualTwistEquiv` followed by the contragredient of the inverse equivalence.
Since `z = 1`, the shifted parameters `τ * z` and `τ⁻¹ * z⁻¹` are `τ` and `τ⁻¹`.

`conjugateDynamicEquiv` carries an equivalence of representatives to an
equivalence of their conjugated inducing objects by applying the conjugation and
pullback functors to the corresponding isomorphism.

`regularRepresentative_of_twist` applies this to the base representative of the
orbit and to a representative `A` whose orbit point is the twist of the base
point by `x`. The Library's `WeylSections.targetTwistEquiv` identifies the
conjugated inducing object of the literal twist with the twist of the conjugated
base object by the conjugated chart image of `x`, together with a remaining twist
by the trivial character, which `twistEquivOfEqOne` removes. The literal twist
and `A` define the same orbit point, so they are equivalent smooth
representations, and `conjugateDynamicEquiv` finishes the chain. The chart image
of `x` is `Ψ x`, where `Ψ` is `characterRestrictEquiv` followed by
`unitaryConjugateEquiv`.

## Almost every orbit point

`ae_regularRepresentative` proves that, for almost every point `ω` of the orbit
for `GlobalSynthesis.componentOrbitMeasure`, the representative
`Classical.choose (GlobalSynthesis.componentOrbitPoint_surjective … ω)` satisfies
`RegularRepresentative`. The image of the kernel-scaled unitary character Haar
measure `SourceMeasure.unitaryCharacterHaar` under `Ψ` is a Haar measure
(`ContinuousMulEquiv.isHaarMeasure_map`). `exists_regularizedWeakOpenConullChart`
applied to the base representative and this measure gives three continuations
and an open conull set `R` of parameters at which they have the required
regularity. Its preimage under `Ψ` is open and conull for the source Haar measure
(`ae_of_ae_map`). `GlobalSynthesis.ae_componentOrbit_of_unitaryOpen` then
transfers the property from the twisting parameters in this preimage to almost
every orbit point, through `regularRepresentative_of_twist`.
