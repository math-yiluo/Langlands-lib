# The strict end ring is strictly henselian, for every field

Notation is that of [the strict target trait](StrictTargetTrait.md) and
[the structure of the strict end ring](StrictTargetTraitStructure.md): `k` is a field,
`K' = endField k`, `Ω_s = endGenericClosure k` the chosen separable closure of `K'`,
`C = endConstants k` the field of geometric constants (the algebraic closure of `k` in `Ω_s`,
for the algebra structure `endClosureConstantAlgebra k`), and `R^nr = endStrictRing k` the
strict end ring.

The module `Langlands.Correspondence.Laumon.StrictTargetTraitStructure` proves that `R^nr` is
strictly henselian when `k` is finite (`isStrictlyHenselianLocalRing_endStrictRing`), through the
algebraic closedness of the constants, which uses the completion `k((t))`. The module
`Langlands.Correspondence.Laumon.StrictTargetTraitStrictlyHenselian` proves it for every field
`k`: only the separable closedness of the residue field is needed, and that holds for `C` without
any hypothesis on `k`.

## Results

- `isSepClosed_algebraicClosure`: for fields `F ⊆ E` with `E` separably closed, the algebraic
  closure `algebraicClosure F E` of `F` in `E` is separably closed. By Mathlib's
  `IsSepClosed.separableClosure_eq_bot_iff` it suffices that the separable closure of
  `F' = algebraicClosure F E` in `E` is `F'` itself. An element `x` of `E` separable over `F'` is
  integral over `F'`, hence integral over `F` (`isIntegral_trans`), hence lies in `F'`. The lemma
  is a general fact about fields; it stands in the namespace `Langlands.Henniart.Laumon` with the
  other results of the module.
- `isSepClosed_endConstants`: `C` is separably closed. `Ω_s` is a separable closure of `K'`
  (`IsSepClosure.sep_closed`), so it is separably closed, and `C` is the algebraic closure of `k`
  in it; the previous lemma applies.
- **`isStrictlyHenselianLocalRing_endStrictRing'`** (instance, every field `k`): `R^nr` is a
  strictly henselian local ring. It is henselian (`henselianLocalRing_endStrictRing`), and its
  residue field is isomorphic to `C`: the quotient by the maximal ideal is the quotient by
  `strictMaximalIdeal k` (`maximalIdeal_endStrictRing`, `Ideal.quotEquivOfEq`), which reduction
  identifies with `C` (`strictConstantsResidueEquiv`). Separable closedness passes along a ring
  isomorphism of fields (`IsSepClosed.of_ringEquiv`).

For finite `k` the two instances give the same proposition; strict henselianity is a
`Prop`-valued class, so no two different instances of it can conflict.

## Source

The spectrum of `R^nr` models the pointed strict henselization of SGA 7 XIII, (2.1.3)–(2.1.4),
p. 100, as cited in [the strict target trait](StrictTargetTrait.md), and a strict henselization
is strictly henselian. This module proves strict henselianity for the model of `R^nr` as an
integral closure, whose residue field is identified with the field of constants.

## Imports

The module imports `Langlands.Correspondence.Laumon.StrictTargetTraitStructure`.
