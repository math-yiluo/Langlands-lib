# Twist, contragredient and ambient symmetries of the Plancherel weight

Lean module: `Langlands.Representation.Plancherel.PlancherelWeightSymmetry`, namespace
`Langlands.Plancherel`.

The Library's `plancherelWeight` (`RationalUnitaryRegularValue`) is the Plancherel weight
`w ↦ μ(A ⊗ w)` of a representation `A` of the Levi `levi χ` of a cocharacter `χ = ζ ≫ i`, as a
function of a unitary unramified character `w` of the parameter group. By `plancherelWeight_eq`
it is
`plancherelDensityConstant i ζ K hK * value(j_A⁻¹)(w)`, where `j_A` is the canonical scalar
`conditionalCanonicalRationalScalar` and `value` is `rationalUnitaryValue`, the value at unitary
characters of a rational function regular there. The constant does not depend on `A`. This module
proves three symmetries of the weight, used for the orbit comparisons attached to Waldspurger
(2003), Remarque VIII.2.2.

## Values of the inverted function

For a connected reductive `G`, `ι = rationalUnramifiedFunctionFieldInversion` is the
automorphism `f ↦ (z ↦ f(z⁻¹))` of the rational function field of the unramified characters.

- `RationalFunctionUnitaryRegular.inversion`: if `f` is regular at every unitary character, so
  is `ι f`. At `z` write `f = m / n` with `n(z⁻¹) ≠ 0`; then `ι f = ι m / ι n` with
  `(ι n)(z) ≠ 0` (`unramifiedRegularInversion_apply`).
- `rationalUnitaryValue_inversion`: the value of `ι f` at `z` is the value of `f` at `z⁻¹`, by
  `rationalUnitaryValue_eq` applied to these two quotient presentations.

## The Plancherel weight

The continuation data, convergence sets, irreducibility loci and regularity hypotheses of the
two sides are independent.

- `plancherelWeight_twist`: if `B ≅ A ⊗ τ` for a unitary unramified character `τ`, then the
  weight of `B` at `w` is the weight of `A` at `τ w`. By
  `DynamicOppositeScalarTwist.conditionalCanonicalRationalScalar_twist`, `j_B⁻¹` is the
  translate of `j_A⁻¹` by `τ`; then `rationalUnitaryValue_congr` and
  `rationalUnitaryValue_translation`.
- `plancherelWeight_ambient`: if `τ` is the restriction of an unramified character `η` of the
  ambient group (`DynamicOppositeAmbientTwist.restrictedAmbientParameter`), the weight of `A` at
  `τ w` is the weight at `w`. The canonical scalar is fixed by this translation
  (`conditionalCanonicalRationalScalar_ambient_fixed`), hence so is its inverse, and
  `rationalUnitaryValue_mul_left_of_translation_eq` applies.
- `plancherelWeight_contragredient_twist`: let `A` be admissible with an invariant positive
  definite form, `K` stable under the Levi projections of the dynamic parabolic and its
  opposite, and `A'` a representation with `A' ⊗ τ ≅ A^∨`. Then the weight of `A'` at `τ w` is
  the weight of `A` at `w⁻¹`. The canonical scalar of `A^∨` is the translate by `τ` of that of
  `A'` (twist transport) and the inversion of that of `A`
  (`DynamicOppositeContragredientDomain.conditionalCanonicalRationalScalar_contragredient`).
  So the translate of `j_{A'}⁻¹` by `τ` is `ι (j_A⁻¹)`, and the values are compared by
  `rationalUnitaryValue_translation` and `rationalUnitaryValue_inversion`. The contragredient
  enters only through its continuation data and its canonical scalar: no regularity of
  `j_{A^∨}⁻¹` is assumed.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après
Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333: the Plancherel density of V.2.1.
Remarque VIII.2.2 states `μ(ω ⊗ χ) = μ(ω)` for ambient `χ`; the twist and contragredient
identities here are the corresponding comparisons for the parametrization of an orbit and for
the contragredient orbit, from IV.3 (2).
