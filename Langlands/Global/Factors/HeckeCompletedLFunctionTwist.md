# Completed Hecke L-functions: existence and norm twists

The module `Langlands.Global.Factors.HeckeCompletedLFunctionTwist` proves facts about the
completed L-function `HeckeCharacter.IsCompletedLFunction χ Λ` of a Hecke character `χ`
(module `Langlands.Global.Factors.HeckeCompletedLFunction`): `Λ` is meromorphic on `ℂ` and, on a
right half-plane, the Euler product of the finite local factors of `χ` converges to `Λ s` times
the product of the denominators `1/Γ_ℝ`, `1/Γ_ℂ` of the archimedean local factors of `χ`.

## Existence

`HeckeCharacter.exists_isCompletedLFunction`: every Hecke character has a completed
L-function. The proof applies Hecke's functional equation `heckeGlobalFunctionalEquation_proof`
(Tate 1979, Theorem 3.5.3) to `χ` and to the standard additive character
`HeckeFunctionalEquation.standardGlobalAdditiveCharacter` of the adeles. The first part of that
theorem supplies the local data (additive components, self-dual measures, and presentations of
the archimedean components of `χ` and `χ⁻¹`). The second part then gives a meromorphic `Λ`
whose Euler product identity is the one in the definition.

## Twisting by a power of the idele norm

`HeckeCharacter.IsCompletedLFunction.eq_add_of_mul_normPower`: let `Λ` be a completed
L-function of `χ` and `Λ'` one of `χ ‖·‖^a` (`χ * HeckeCharacter.normPower K a`, `a ∈ ℂ`). Then

`Λ' s = Λ (s + a)`

at every `s` such that `Λ'` is holomorphic at `s` and `Λ` is holomorphic at `s + a`. This is the
identity `L(χ‖·‖^a ‖·‖^s) = L(χ‖·‖^{s+a})` (Tate 1979, Section 3). The conclusion is restricted to
such points because `IsCompletedLFunction` determines `Λ` only away from a discrete set: the
predicate uses Mathlib's `MeromorphicOn`, which leaves the values at poles free.

The proof has three steps.

1. **Archimedean factors.** At a real place the components of the two characters differ by
   `|·|^a`; at a complex place they differ by the factor `|z|^{2a} = (|z|²)^a`, with `|z|` the
   Euclidean norm, that is, by the `a`-th power of the normalized absolute value `|z|²` of `ℂ`
   (`realCharacter_mul_normPower_of_isRealCharacterPresentation`,
   `complexCharacter_mul_normPower_of_isComplexCharacterPresentation`). The presentation data
   then differ only in the exponent, which is shifted by `a`. At a real place, values on the
   positive reals fix the exponent and the value at `-1` fixes the parity. At a complex place,
   values on the positive reals fix the exponent, and a point `z` of the unit circle with
   `z^{w' - w} = -1` shows that the weights agree. So the L-factor denominators satisfy
   `d'(s) = d(s + a)` (`realCharacterData_lFactor_denominator_eq_of_twist`,
   `complexCharacterData_lFactor_denominator_eq_of_twist`).
2. **Right half-plane.** The finite local factors satisfy `L_v(χ_v|·|^a, s) = L_v(χ_v, s + a)`
   (`KazhdanPatterson.finiteTateFactor_mul_normPower`). The two Euler products are therefore the
   same product, and uniqueness of limits gives `Λ'(s) D'(s) = Λ(s + a) D'(s)`, where `D'` is
   the archimedean denominator of the twist. For `Re s` larger than every shift `|c_v|` of the
   Gamma factors, `D'(s) ≠ 0` (`Complex.Gammaℝ_ne_zero_of_re_pos`, and `Γ_ℂ` through
   `Complex.Gamma_ne_zero_of_re_pos`). So `Λ' s = Λ (s + a)` on a right half-plane.
3. **Identity theorem.** `g(s) = Λ' s - Λ (s + a)` is meromorphic on `ℂ` and vanishes on an open
   half-plane. Its order is `⊤` at a point there, hence at every point of the connected plane
   (`MeromorphicOn.meromorphicOrderAt_eq_top_of_isPreconnected`). So `g` vanishes on a punctured
   neighbourhood of any `s`. Where `g` is holomorphic, continuity gives `g(s) = 0`.

## Characters compared on ideles

Write `N(x) = ‖x‖ ∈ ℝ_{>0}` for the idelic norm (`IdeleAbsoluteValue.full K x`).

- `HeckeCharacter.normPower_onIdeles`: on ideles, the Hecke character `‖·‖^a` is
  `x ↦ N(x)^a` (complex power of a positive real). Both sides are `exp(a log N(x))`.
- `HeckeCharacter.ext_onIdeles`: two Hecke characters that agree on every idele are equal, since
  every idele class is the class of an idele.
- `HeckeCharacter.IsCompletedLFunction.eq_of_onIdeles_mul_cpow`: let `Λ` be a completed
  L-function of `χ` and `Λ'` one of `χ'`. If `χ'(x) N(x)^{z'} = χ(x) N(x)^z` for every idele
  `x`, then `Λ'(s') = Λ(s)` for `s = s' + (z - z')`, wherever `Λ'` is holomorphic at `s'` and
  `Λ` at `s`. Proof: the hypothesis says `χ' = χ ‖·‖^{z - z'}` (by the two previous lemmas), and
  the twist lemma above applies.
- `HeckeCharacter.IsCompletedLFunction.inv_eq_of_onIdeles_mul_cpow_eq_one`: let `Λ` be a
  completed L-function of `χ` and `Λ'` one of `χ'⁻¹`. If
  `χ'(x) N(x)^{z'} · χ(x) N(x)^z = 1` for every idele `x`, then `Λ'(s') = Λ(s)` for
  `s = s' + (z + z')`, under the same holomorphy conditions. Proof: the hypothesis says
  `χ'⁻¹(x) N(x)^{-z'} = χ(x) N(x)^z`, and the previous lemma applies with `-z'` in place of
  `z'`.
- `HeckeCharacter.IsCompletedLFunction.inv_eq_of_onIdeles_mul_cpow`: let `Λ` be a completed
  L-function of `χ⁻¹` and `Λ'` one of `χ'⁻¹`. If `χ'(x) N(x)^{z'} = χ(x) N(x)^z` for every idele
  `x`, then `Λ'(s') = Λ(s)` for `s = s' + (z' - z)`, under the same holomorphy conditions.
  Proof: inverting the hypothesis gives `χ'⁻¹(x) N(x)^{-z'} = χ⁻¹(x) N(x)^{-z}`, and
  `eq_of_onIdeles_mul_cpow` applies to `χ⁻¹`, `χ'⁻¹` with exponents `-z`, `-z'`.

These are the forms in which the identities `L(χ'‖·‖^{z'}, s) = L(χ‖·‖^z, s)` are used when the
characters are only known through their values on ideles.

## References

- J. Tate, *Number theoretic background*, in *Automorphic forms, representations and
  L-functions* (Corvallis 1977), Proc. Sympos. Pure Math. 33, Part 2, 1979, Sections 3.1
  and 3.5.
