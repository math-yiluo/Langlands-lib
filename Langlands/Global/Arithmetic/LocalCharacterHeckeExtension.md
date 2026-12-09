# Every continuous character of a finite completion is a component of a Hecke character

The module `Langlands.Global.Arithmetic.LocalCharacterHeckeExtension` removes the unitarity
hypothesis from `Langlands.Global.UnitaryLocalCharacterExtensionStatement` (proved in the Library
as `Langlands.Global.unitaryLocalCharacterExtension`): every continuous character
`ψ : (FiniteCompletion F v)ˣ →ₜ* ℂˣ` of the units of the completion of a number field `F` at a
finite place `v` is the component at `v` of a Hecke character whose absolute value is a real power
of the idelic norm.

## Declarations

- `norm_eq_one_of_zpow_mem_isCompact`: for a topological group `G`, a continuous character
  `χ : G →ₜ* ℂˣ`, a compact set `S` and an element `a` with `a ^ k ∈ S` for every integer `k`,
  `‖χ a‖ = 1`.
- `norm_finiteCompletion_character_eq_one`: a continuous character of `(FiniteCompletion F v)ˣ`
  has absolute value `1` at every unit of norm `1`.
- `finiteCompletionCharacterNorm v ψ`: the continuous character `x ↦ ‖ψ x‖` (with values in the
  positive reals inside `ℂˣ`), with `finiteCompletionCharacterNorm_apply`.
- `exists_heckeCharacter_finiteComponent_eq v ψ`: there are a Hecke character `Ψ` and a real
  number `a` with `Ψ.finiteComponent v = ψ` and `‖Ψ x‖ = |x|^a` for every idele class `x`, where
  `|x|` is `IdeleAbsoluteValue.ideleClass F x`.

## Mathematical source

For a quasi-character `c` of the multiplicative group of a local field, Tate's thesis (§2.3,
Theorem 2.3.1, printed p. 311, and the remark after it, printed p. 312) writes `c(α) = c̃(α̃)|α|^s`, with `c̃` a
character of the compact unit group, so that `|c(α)| = |α|^σ` with `σ = Re(s)`. Combined with the
extension of unitary local characters, this gives the theorem. The theorem itself is not stated in
the source; the module derives it.

## Proof

1. *Compactness.* If all powers `a^k` lie in a compact set `S`, the continuous function
   `x ↦ ‖χ x‖` is bounded by some `M` on `S`, so `‖χ a‖^k ≤ M` for every integer `k`. If
   `‖χ a‖ > 1`, the positive powers are unbounded (`pow_unbounded_of_one_lt`); if `‖χ a‖ < 1`,
   the negative ones are. Hence `‖χ a‖ = 1`. For a finite completion the set of units of norm `1`
   is compact (`Langlands.Global.isCompact_norm_eq_one_units`) and closed under integer powers,
   which gives `norm_finiteCompletion_character_eq_one`.
2. *The absolute value of `ψ`.* Choose `b` in the completion with valuation `exp 1`
   (`valuedAdicCompletion_surjective`), so `‖b‖ > 1`, and put
   `a = log ‖ψ b‖ / log ‖b‖`. The characters `ρ = finiteCompletionCharacterNorm v ψ` and the
   component at `v` of the Hecke character `normPower F a` (whose value at `x` is
   `exp(a log ‖x‖)`, `HeckeCharacter.normPower_finiteComponent`) are both trivial on the integral
   units: the first by step 1, since integral units have valuation `1` and hence norm `1`, the
   second by `HeckeCharacter.normPower_isUnramifiedAt`. They agree at `b` by the choice of `a`.
   Hence they are equal (`HeckeCharacter.finiteComponent_ext_of_generator`).
3. *The unitary part.* The quotient `θ = ψ / ρ` has absolute value `1` everywhere, so
   `unitaryLocalCharacterExtension` gives a unitary Hecke character `Θ` with
   `Θ.finiteComponent v = θ`.
4. *Conclusion.* `Ψ = Θ · normPower F a` has component `θ · ρ = ψ` at `v`
   (`HeckeCharacter.finiteComponent_mul`), and
   `‖Ψ x‖ = ‖Θ x‖ · |x|^a = |x|^a` by `HeckeCharacter.normPower_ofReal_apply`.
