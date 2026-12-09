import Langlands.Global.Arithmetic.UnitaryLocalCharacterExtensionProof
import Langlands.Global.UniquePlaceCompletionNorm
import Langlands.Global.HeckeNormPower

/-! # Every continuous character of a finite completion is a component of a Hecke character -/

noncomputable section

set_option autoImplicit false

universe u

namespace Langlands.Global

open scoped WithZero NNReal

/-- A continuous complex character has norm one at an element all of whose integer powers lie in a
fixed compact set. -/
theorem norm_eq_one_of_zpow_mem_isCompact {G : Type*} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℂˣ) {S : Set G} (hS : IsCompact S) {a : G} (ha : ∀ k : ℤ, a ^ k ∈ S) :
    ‖(χ a : ℂ)‖ = 1 := by
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn
    (Units.continuous_val.comp (map_continuous χ)).continuousOn
  have hbound (k : ℤ) : ‖(χ a : ℂ)‖ ^ k ≤ M := by
    have h : ‖((χ (a ^ k) : ℂˣ) : ℂ)‖ ≤ M := hM _ (ha k)
    rw [map_zpow, Units.val_zpow_eq_zpow_val, norm_zpow] at h
    exact h
  have hpos : 0 < ‖(χ a : ℂ)‖ := norm_pos_iff.mpr (χ a).ne_zero
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt M ((one_lt_inv₀ hpos).mpr hlt)
    have h := hbound (-(k : ℤ))
    rw [zpow_neg, zpow_natCast, ← inv_pow] at h
    exact absurd h (not_le.mpr hk)
  · obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt M hgt
    have h := hbound k
    rw [zpow_natCast] at h
    exact absurd h (not_le.mpr hk)

variable {F : Type u} [Field F] [NumberField F]

/-- A continuous complex character of the units of a finite completion has norm one at the units of
norm one. -/
theorem norm_finiteCompletion_character_eq_one (v : FinitePlace F)
    (ψ : (FiniteCompletion F v)ˣ →ₜ* ℂˣ) {a : (FiniteCompletion F v)ˣ}
    (ha : ‖(a : FiniteCompletion F v)‖ = 1) : ‖(ψ a : ℂ)‖ = 1 :=
  norm_eq_one_of_zpow_mem_isCompact ψ (isCompact_norm_eq_one_units v) fun k => by
    change ‖((a ^ k : (FiniteCompletion F v)ˣ) : FiniteCompletion F v)‖ = 1
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, ha, one_zpow]

/-- The absolute value `x ↦ ‖ψ x‖` of a continuous complex character `ψ` of the units of a finite
completion, as a continuous character with positive real values. -/
def finiteCompletionCharacterNorm (v : FinitePlace F) (ψ : (FiniteCompletion F v)ˣ →ₜ* ℂˣ) :
    (FiniteCompletion F v)ˣ →ₜ* ℂˣ where
  toFun x := Units.mk0 ((‖(ψ x : ℂ)‖ : ℝ) : ℂ)
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (ψ x).ne_zero))
  map_one' := by
    apply Units.ext
    simp
  map_mul' x y := by
    apply Units.ext
    simp
  continuous_toFun := by
    have hc : Continuous fun x : (FiniteCompletion F v)ˣ => ((‖(ψ x : ℂ)‖ : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        (continuous_norm.comp (Units.continuous_val.comp ψ.continuous))
    refine Units.continuous_iff.mpr ⟨hc, ?_⟩
    simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
    exact hc.inv₀ fun x => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (ψ x).ne_zero)

theorem finiteCompletionCharacterNorm_apply (v : FinitePlace F)
    (ψ : (FiniteCompletion F v)ˣ →ₜ* ℂˣ) (x : (FiniteCompletion F v)ˣ) :
    (finiteCompletionCharacterNorm v ψ x : ℂ) = ((‖(ψ x : ℂ)‖ : ℝ) : ℂ) :=
  rfl

/-- **Globalization of a local character.** Every continuous complex character `ψ` of the units
of the completion at a finite place `v` is the component at `v` of a Hecke character `Ψ` whose
absolute value is a real power `|·|^a` of the idelic norm: `Ψ = Ψ₀ · |·|^a` with `Ψ₀` unitary. -/
theorem exists_heckeCharacter_finiteComponent_eq (v : FinitePlace F)
    (ψ : (FiniteCompletion F v)ˣ →ₜ* ℂˣ) :
    ∃ (Ψ : HeckeCharacter F) (a : ℝ), Ψ.finiteComponent v = ψ ∧
      ∀ x : IdeleClasses F,
        ‖(Ψ x : ℂ)‖ = ((IdeleAbsoluteValue.ideleClass F x : ℝ≥0) : ℝ) ^ a := by
  classical
  obtain ⟨b, hb⟩ :=
    IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_surjective F v
      (WithZero.exp (1 : ℤ))
  have hb0 : b ≠ 0 := by
    intro h
    exact (WithZero.exp_ne_zero (a := (1 : ℤ)))
      (by simpa only [h, map_zero] using hb.symm)
  let bU : (FiniteCompletion F v)ˣ := Units.mk0 b hb0
  have hbn : 1 < ‖b‖ := by
    apply (Valued.toNormedField.one_lt_norm_iff (Γ₀ := ℤᵐ⁰)).mpr
    rw [hb]
    exact (WithZero.exp_lt_exp).mpr (show (0 : ℤ) < 1 by decide)
  have hlog : Real.log ‖b‖ ≠ 0 := ne_of_gt (Real.log_pos hbn)
  let ρ := finiteCompletionCharacterNorm v ψ
  let a : ℝ := Real.log ‖(ψ bU : ℂ)‖ / Real.log ‖b‖
  have hρ : ρ = (HeckeCharacter.normPower F a).finiteComponent v := by
    refine HeckeCharacter.finiteComponent_ext_of_generator v ρ _ ?_
      (HeckeCharacter.normPower_isUnramifiedAt F a v) bU hb ?_
    · intro u hu
      have hv : (Valued.v : Valuation (FiniteCompletion F v) ℤᵐ⁰) u.val = 1 :=
        (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one
          (K := F) (v := v) (a := u)).mp hu
      have hn : ‖u.val‖ = 1 := (Valued.toNormedField.norm_eq_one_iff (Γ₀ := ℤᵐ⁰)).mpr hv
      apply Units.ext
      rw [finiteCompletionCharacterNorm_apply, norm_finiteCompletion_character_eq_one v ψ hn,
        Complex.ofReal_one, Units.val_one]
    · apply Units.ext
      rw [HeckeCharacter.normPower_finiteComponent, finiteCompletionCharacterNorm_apply,
        ← Complex.ofReal_mul]
      change ((‖(ψ bU : ℂ)‖ : ℝ) : ℂ) = Complex.exp ((a * Real.log ‖b‖ : ℝ) : ℂ)
      rw [div_mul_cancel₀ _ hlog, ← Complex.ofReal_exp,
        Real.exp_log (norm_pos_iff.mpr (ψ bU).ne_zero)]
  let θ := ψ / ρ
  have hθ : ∀ x, ‖(θ x : ℂ)‖ = 1 := by
    intro x
    change ‖((ψ x / ρ x : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_div_eq_div_val, norm_div, finiteCompletionCharacterNorm_apply,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (ψ x).ne_zero)]
  obtain ⟨Θ, hΘu, hΘ⟩ := unitaryLocalCharacterExtension F v θ hθ
  refine ⟨Θ * HeckeCharacter.normPower F a, a, ?_, ?_⟩
  · rw [HeckeCharacter.finiteComponent_mul, hΘ, ← hρ]
    exact div_mul_cancel ψ ρ
  · intro x
    change ‖(Θ x : ℂ) * (HeckeCharacter.normPower F a x : ℂ)‖ = _
    have hpos : 0 ≤ ((IdeleAbsoluteValue.ideleClass F x : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    rw [norm_mul, hΘu x, one_mul, HeckeCharacter.normPower_ofReal_apply, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hpos a)]

end Langlands.Global
