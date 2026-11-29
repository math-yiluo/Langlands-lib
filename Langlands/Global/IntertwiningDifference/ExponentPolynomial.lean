import Langlands.Global.AdelicIntertwiningWeakContinuationReduction

/-! # Translation polynomials from finite-dimensional spans of translates -/

noncomputable section

open Polynomial

set_option autoImplicit false

namespace Langlands.Global

variable {Γ : Type*} [Group Γ]

/-- If the left translates of `ψ` by a subgroup `S` of `Γ` span a finite-dimensional space, then
for each `x ∈ S` some nonzero polynomial in left translation by `x` annihilates `ψ`. All powers
of `x` belong to `S`, so the first `d + 1` translates by powers of `x` are linearly dependent
when the span has dimension `d`. -/
theorem exists_aeval_leftTranslationEnd_eq_zero_of_finiteDimensional {S : Subgroup Γ}
    {ψ : Γ → ℂ}
    (hW : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun x : S => fun g => ψ (x * g))))
    {x : Γ} (hx : x ∈ S) :
    ∃ D : ℂ[X], D ≠ 0 ∧ aeval (leftTranslationEnd x) D ψ = 0 := by
  classical
  set W := Submodule.span ℂ (Set.range fun x : S => fun g => ψ (x * g)) with hWdef
  set d := Module.finrank ℂ W
  have hmem : ∀ k : ℕ, (fun g => ψ (x ^ k * g)) ∈ W := fun k =>
    Submodule.subset_span ⟨⟨x ^ k, pow_mem hx k⟩, rfl⟩
  let v : Fin (d + 1) → W := fun k => ⟨fun g => ψ (x ^ (k : ℕ) * g), hmem k⟩
  have hnot : ¬ LinearIndependent ℂ v := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp [d] at this
  obtain ⟨c, hc, k₀, hk₀⟩ := Fintype.not_linearIndependent_iff.mp hnot
  let D : ℂ[X] := ∑ k : Fin (d + 1), C (c k) * X ^ (k : ℕ)
  have hcoeff : ∀ k : Fin (d + 1), D.coeff k = c k := by
    intro k
    simp only [D, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      rw [ite_eq_right_iff]
      exact fun h => absurd (Fin.ext h.symm) hj
    · simp
  refine ⟨D, fun hD => hk₀ ?_, ?_⟩
  · rw [← hcoeff, hD, coeff_zero]
  · have hval := congrArg Subtype.val hc
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, v] at hval
    simp only [D, map_sum, map_mul, aeval_C, aeval_X_pow, LinearMap.sum_apply,
      Module.End.mul_apply, Module.algebraMap_end_apply]
    rw [← hval]
    refine Finset.sum_congr rfl fun k _ => ?_
    funext g
    simp [leftTranslationEnd_pow_apply]

/-- Since left translations are invertible, a nonzero annihilating translation polynomial can be
chosen without the root `0`. -/
theorem exists_aeval_leftTranslationEnd_eq_zero_eval_zero_ne_zero (x : Γ) {ψ : Γ → ℂ}
    {D : ℂ[X]} (hD : D ≠ 0) (h : aeval (leftTranslationEnd x) D ψ = 0) :
    ∃ D' : ℂ[X], D' ≠ 0 ∧ D'.eval 0 ≠ 0 ∧ aeval (leftTranslationEnd x) D' ψ = 0 := by
  obtain ⟨D', hD', hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd D hD 0
  refine ⟨D', fun h0 => hD (by rw [hD', h0, mul_zero]), fun h0 => hndvd ?_, ?_⟩
  · exact dvd_iff_isRoot.mpr h0
  · have hinj : ∀ m : ℕ, Function.Injective (leftTranslationEnd x ^ m) := by
      intro m φ₁ φ₂ hφ
      funext g
      have := congrFun hφ ((x ^ m)⁻¹ * g)
      simpa [leftTranslationEnd_pow_apply] using this
    have hT : aeval (leftTranslationEnd x) ((X - C (0 : ℂ)) ^ D.rootMultiplicity 0) =
        leftTranslationEnd x ^ D.rootMultiplicity 0 := by
      simp
    apply hinj (D.rootMultiplicity 0)
    rw [map_zero, ← hT, ← Module.End.mul_apply, ← map_mul, ← hD', h]

/-- Combination: a nonzero annihilating polynomial without the root `0`. -/
theorem exists_aeval_eq_zero_eval_zero_ne_zero_of_finiteDimensional {S : Subgroup Γ}
    {ψ : Γ → ℂ}
    (hW : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun x : S => fun g => ψ (x * g))))
    {x : Γ} (hx : x ∈ S) :
    ∃ D : ℂ[X], D ≠ 0 ∧ D.eval 0 ≠ 0 ∧ aeval (leftTranslationEnd x) D ψ = 0 := by
  obtain ⟨D, hD, h⟩ := exists_aeval_leftTranslationEnd_eq_zero_of_finiteDimensional hW hx
  exact exists_aeval_leftTranslationEnd_eq_zero_eval_zero_ne_zero x hD h

end Langlands.Global
