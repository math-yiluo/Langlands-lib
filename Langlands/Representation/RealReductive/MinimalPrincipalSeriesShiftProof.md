# Proof of the shift of a minimal principal series into the region `Re(ν − ρ) > 0`

`minimalPrincipalSeriesShift` proves `MinimalPrincipalSeriesShiftStatement`. Let `R` be a linear real
reductive group of inner type, `P` a minimal parabolic pair and `d` the data of a minimal principal
series with inducing representation `σ` of `M` and exponent `ν`. The statement asks for the
following data:

- a principal series `d'` whose exponent `ν'` has `ν' − ρ ∈ P.positiveConeTranslate 0`;
- a finite-dimensional `ℂⁿ` with a representation of `K` and an action of `𝔤_ℂ`;
- a surjective linear map `T : HC(d') ⊗ ℂⁿ → HC(d)` of Harish-Chandra spaces that intertwines the
  tensor product actions of `K` and `𝔤_ℂ` with those of every Harish-Chandra module structure on
  `HC(d)`.

The proof follows the idea of the proof of Proposition 5.5.5 of Wallach, *Real Reductive Groups I*
(1988), printed p. 155: realize `I(σ, ν)` as a quotient of `I(σ, ν + λ) ⊗ E` for a
finite-dimensional module `E` with large `λ`, by multiplying induced functions by matrix
coefficients of `E`. The finite-dimensional module and the shift are chosen as follows.

1. **The shift.** `ParabolicPair.exists_add_ofReal_rho_sub_mem_positiveConeTranslate`: there is
   `j ∈ ℕ` with `Re(ν + 4jρ − ρ)(H_α) > 0` for every positive root `α` and every `H_α ∈ 𝔞` dual to
   `α` for the trace form. Since `P` is minimal, `ρ(H_α) > 0`
   (`ParabolicPair.rho_pos_of_isTraceDual`, module `MinimalParabolicRhoPositive`), so each of the
   finitely many conditions holds for all large `j`. Set `μ = 4jρ` and `d' = d.shift μ`
   (`MinimalPrincipalSeriesData.shift`, exponent `ν + μ`).
2. **The finite-dimensional module.** `E = P.nilradicalCoeffSpace j` is the span of the left
   translates of `φ^{2j}`, where `φ(x) = det [B(Ad(x) nᵢ, nⱼ†)]` for a basis `nᵢ` of the
   nilradical `𝔫` (module `NilradicalCoefficientSpace`). `E` is a translation space
   (`ParabolicPair.isTranslationSpace_nilradicalCoeffSpace`). Its members are right covariant with
   exponent `4jρ`, since `f(x s) = det(Ad(s)|𝔫)^{2j} f(x) = e^{4jρ(H(s))} f(x)`
   (`ParabolicPair.isRightCovariant_of_mem_nilradicalCoeffSpace`). The space `ℂⁿ`, `n = dim E`, carries
   the representation `IsTranslationSpace.compactRep` of `K` and the action
   `IsTranslationSpace.lieRep` of `𝔤_ℂ` (module `FiniteTranslationRepresentation`).
3. **The map.** `T = MinimalPrincipalSeriesData.shiftMap d μ`, `T(F ⊗ v) = f_v|_K · F` (module
   `InductionShiftOperator`), with its compatibility with `K` and `𝔤_ℂ`
   (`MinimalPrincipalSeriesData.shiftMap_compactAction` and
   `MinimalPrincipalSeriesData.shiftMap_lieAction`).
4. **Surjectivity.** `w = φ(1)^{−2j} φ^{2j} ∈ E` satisfies `w(1) = 1`, because `φ(1) ≠ 0`
   (`ParabolicPair.funLeftTranslate_nilradicalCoeffDet_pow_self_ne_zero`). It is fixed by the
   left translations by `K ∩ M` (`ParabolicPair.funLeftTranslate_nilradicalCoeffDet_pow`), so
   `MinimalPrincipalSeriesData.shiftMap_surjective` applies.

The module also proves `ParabolicPair.ComplexDual.ofReal_apply`: the complexification of a real
linear form on `𝔞` takes the real values of the form.

The statement asks for no compatibility between the actions of `K` and `𝔤_ℂ` on `ℂⁿ`, and this
module proves none; both actions are derived from the left translation representation of `G` on
`E`.
