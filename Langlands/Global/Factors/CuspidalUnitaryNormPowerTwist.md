# Unitary norm-power twists to the split centre

Module `Langlands.Global.Factors.CuspidalUnitaryNormPowerTwist`, namespace `Langlands.Global`.
It contains

- the proposition `CuspidalUnitaryNormPowerTwistStatement.{u}` and its proof
  `cuspidalUnitaryNormPowerTwist`;
- in namespace `Langlands.Global.NormPowerTwist`, the lemmas
  `exists_unitaryNormPower_twist_isTrivialOnSplitCentre` and `norm_normPower_ofReal_mul_I`.

## Statement

Let `F : Type u` be a number field with compact adele quotient and `T` a cuspidal operator
realization of `GL_(r+1)` over `F` with unitary central character
(`ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter T`). Then there is a
real number `t` such that

- the Hecke character `‖·‖^(t i) = HeckeCharacter.normPower F (t i)` is unitary: its values
  have absolute value one;
- the twist `T.heckeDeterminantTwist (HeckeCharacter.normPower F (t i))` of `T` by
  `‖det‖^(t i)` is trivial on the split centre `A_(GL_(r+1))`
  (`CuspidalPairPoles.IsTrivialOnSplitCentre`): every function in it is invariant under the
  scalar matrices `a I` with `a` a positive real idele.

The Library's `NormPowerTwist.exists_normPower_twist_isTrivialOnSplitCentre` (module
`Langlands.Global.Factors.CuspidalNormPowerTwist`, whose page relates it to the decomposition
`π = π₀ ⊗ |det|^λ` of Jacquet–Shalika II, (4.2)) gives the twist for some complex exponent.
This module shows that the exponent is purely imaginary when the central character of `T` is
unitary.

## Proof

`exists_unitaryNormPower_twist_isTrivialOnSplitCentre`: let `l` be the complex number of
`exists_normPower_twist_isTrivialOnSplitCentre T`, so that the twist `T'` of `T` by
`‖·‖^(-l)` is trivial on the split centre. Then:

1. `T'` has unitary central character `ω'` (`cuspidalSplitCentreUnitaryCentralCharacter`).
2. `T'` also has central character `‖·‖^(-l)^(r+1) · ω`, where `ω` is the unitary central
   character of `T` (`heckeDeterminantTwist_hasCentralCharacter`, after
   `OperatorRealization.toFiniteRealization_heckeDeterminantTwist`).
3. The central character is unique (`existsUnique_hasCentralCharacter`), so these two agree.
4. Evaluate both at the class of the positive real idele `PositiveRealIdeles.full F e`. There
   `‖·‖^(-l)` takes the value `exp(-l [F : ℚ])` (`normPower_full_expUnit`). Taking absolute
   values gives `exp(-Re(l) [F : ℚ])^(r+1) = 1`, so `Re l = 0`.

Hence `-l = t i` with `t = -Im l`.

`norm_normPower_ofReal_mul_I`: `‖·‖^(t i)` has values `exp(t i log ‖a‖)`, of absolute value one
(`HeckeCharacter.normPower_apply`, `Complex.norm_exp`).

## Use

For an extension `E/F` of number fields, `HeckeCharacter.normPower E s` is the norm pullback
of `HeckeCharacter.normPower F s`, since the idelic norm of `E` is the idelic norm of `F`
composed with the norm map. The statement is formulated with the norm power of the field
of the realization, so it needs no common universe for `F` and `E`.
