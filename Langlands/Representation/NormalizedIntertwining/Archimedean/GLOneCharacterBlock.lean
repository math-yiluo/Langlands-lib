import Langlands.Representation.NormalizedIntertwining.Archimedean.GLOneBlockCharacter
import Langlands.Representation.Archimedean.ComplexStandardDeterminantTwist
import Langlands.Global.RankinSelberg.RealPositionDeterminantTwist
import Langlands.LocalFactor.ComplexCharacterExistence

/-!
# The block of `GL_1(F)` of a character

For a smooth character `η` of `Fˣ` of polynomial growth, the line spanned by `g ↦ η(det g)` is a
block of `GL_1(F)` whose `(𝔤, K)`-module is irreducible and admissible. Over `ℝ` and `ℂ` every
continuous character is smooth of polynomial growth. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean.GLOneBlock

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean

variable {F : Type} [RCLike F]

local notation "R" => Whittaker.rightTranslation ℂ (Langlands.GeneralLinear 1 F)

/-- The function `g ↦ η(det g)` on `GL_1(F)`. -/
def detChar (η : Fˣ → ℂ) (g : Langlands.GeneralLinear 1 F) : ℂ :=
  η (Matrix.GeneralLinearGroup.det g)

/-- A smooth character of `Fˣ` of polynomial growth. -/
structure IsSmoothCharacter (η : Fˣ → ℂ) : Prop where
  map_one : η 1 = 1
  map_mul : ∀ a b, η (a * b) = η a * η b
  smooth : ContMDiff (matrixModel F 1) 𝓘(ℝ, ℂ) ∞ (detChar η)
  growth : ∃ C a : ℝ, ∀ x : Fˣ, ‖η x‖ ≤ C * ‖(x : F)‖ ^ a

theorem norm_matrix_fin_one (A : Matrix (Fin 1) (Fin 1) F) : ‖A‖ = ‖A 0 0‖ := by
  rw [Matrix.linfty_opNorm_def]
  simp

theorem det_val_fin_one (g : Langlands.GeneralLinear 1 F) :
    ((Matrix.GeneralLinearGroup.det g : Fˣ) : F) = (g : Matrix (Fin 1) (Fin 1) F) 0 0 := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_unique]
  rfl

/-- On `GL_1(F)`, `‖det g‖^a ≤ ‖g‖_H^k` for `k ≥ |a|`. -/
theorem norm_det_rpow_le_unitHeight (a : ℝ) (g : Langlands.GeneralLinear 1 F) :
    ‖((Matrix.GeneralLinearGroup.det g : Fˣ) : F)‖ ^ a ≤
      unitHeight (A := Matrix (Fin 1) (Fin 1) F) g ^ ⌈|a|⌉₊ := by
  set x := ‖(g : Matrix (Fin 1) (Fin 1) F) 0 0‖ with hx
  have hinv : ((g⁻¹ : Langlands.GeneralLinear 1 F) : Matrix (Fin 1) (Fin 1) F) 0 0 *
      (g : Matrix (Fin 1) (Fin 1) F) 0 0 = 1 := by
    have h : ((g⁻¹ * g : Langlands.GeneralLinear 1 F) : Matrix (Fin 1) (Fin 1) F) 0 0 = 1 := by
      rw [inv_mul_cancel]; rfl
    rwa [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one] at h
  have hx0 : 0 < x := by
    rw [hx, norm_pos_iff]
    intro h0
    rw [h0, mul_zero] at hinv
    exact zero_ne_one hinv
  have hxinv : ‖((g⁻¹ : Langlands.GeneralLinear 1 F) : Matrix (Fin 1) (Fin 1) F) 0 0‖ = x⁻¹ := by
    have h := congrArg norm hinv
    rw [norm_mul, norm_one] at h
    exact eq_inv_of_mul_eq_one_left h
  set H := unitHeight (A := Matrix (Fin 1) (Fin 1) F) g with hH
  have hH1 : 1 ≤ H := le_max_left _ _
  have hHx : x ≤ H := by
    rw [hH, unitHeight, norm_matrix_fin_one]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hHxinv : x⁻¹ ≤ H := by
    rw [hH, unitHeight, norm_matrix_fin_one ((g⁻¹ : Langlands.GeneralLinear 1 F) : Matrix (Fin 1) (Fin 1) F),
      hxinv]
    exact (le_max_right _ _).trans (le_max_right _ _)
  rw [det_val_fin_one, ← hx]
  have hstep : x ^ a ≤ H ^ |a| := by
    rcases le_or_gt 1 x with h1 | h1
    · calc x ^ a ≤ x ^ |a| := Real.rpow_le_rpow_of_exponent_le h1 (le_abs_self a)
        _ ≤ H ^ |a| := Real.rpow_le_rpow hx0.le hHx (abs_nonneg a)
    · have h1' : 1 ≤ x⁻¹ := one_le_inv_iff₀.mpr ⟨hx0, h1.le⟩
      calc x ^ a = x⁻¹ ^ (-a) := by rw [Real.inv_rpow hx0.le, Real.rpow_neg hx0.le, inv_inv]
        _ ≤ x⁻¹ ^ |a| := Real.rpow_le_rpow_of_exponent_le h1' (neg_le_abs a)
        _ ≤ H ^ |a| := Real.rpow_le_rpow (inv_nonneg.mpr hx0.le) hHxinv (abs_nonneg a)
  calc x ^ a ≤ H ^ |a| := hstep
    _ ≤ H ^ (⌈|a|⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le hH1 (Nat.le_ceil _)
    _ = H ^ ⌈|a|⌉₊ := Real.rpow_natCast H _

section Block

variable {η : Fˣ → ℂ} (hη : IsSmoothCharacter η)
include hη

theorem rightTranslation_detChar (g : Langlands.GeneralLinear 1 F) :
    R g (detChar η) = η (Matrix.GeneralLinearGroup.det g) • detChar η := by
  funext x
  change η (Matrix.GeneralLinearGroup.det (x * g)) = η (Matrix.GeneralLinearGroup.det g) * η _
  rw [map_mul, hη.map_mul, mul_comm]

theorem rightDerivative_detChar (X : Matrix (Fin 1) (Fin 1) F) :
    rightDerivative (matrixModel F 1) X (detChar η) =
      rightDerivative (matrixModel F 1) X (detChar η) 1 • detChar η := by
  funext g
  have h1 : rightDerivative (matrixModel F 1) X (detChar η) g =
      R g (rightDerivative (matrixModel F 1) X (detChar η)) 1 := by
    change _ = rightDerivative (matrixModel F 1) X (detChar η) (1 * g)
    rw [one_mul]
  rw [h1, ← rightDerivative_rightTranslation hη.smooth, rightTranslation_detChar hη]
  have h2 : rightDerivative (matrixModel F 1) X (η (Matrix.GeneralLinearGroup.det g) • detChar η) =
      η (Matrix.GeneralLinearGroup.det g) • rightDerivative (matrixModel F 1) X (detChar η) :=
    iteratedRightDerivative_smul hη.smooth (η (Matrix.GeneralLinearGroup.det g)) [X]
  rw [h2]
  change η (Matrix.GeneralLinearGroup.det g) * _ = _ * η (Matrix.GeneralLinearGroup.det g)
  ring

/-- The block of `GL_1(F)` spanned by `g ↦ η(det g)`. -/
def characterBlock : Block F 1 where
  space := Submodule.span ℂ {detChar η}
  smooth f hf := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hf
    exact ((a • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).contDiff.contMDiff.comp hη.smooth
  translate g f hf := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hf
    refine Submodule.mem_span_singleton.mpr ⟨a * η (Matrix.GeneralLinearGroup.det g), ?_⟩
    rw [map_smul, rightTranslation_detChar hη, smul_smul, mul_comm]
  derivative X f hf := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hf
    have h : rightDerivative (matrixModel F 1) X (a • detChar η) =
        a • rightDerivative (matrixModel F 1) X (detChar η) :=
      iteratedRightDerivative_smul hη.smooth a [X]
    rw [h, rightDerivative_detChar hη, smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
  moderateGrowth f hf := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hf
    obtain ⟨C, e, hCe⟩ := hη.growth
    refine ⟨‖a‖ * C, ⌈|e|⌉₊, fun g => ?_⟩
    have hC : 0 ≤ C := by
      have := hCe 1
      simpa [hη.map_one] using (norm_nonneg _).trans this
    change ‖a * η (Matrix.GeneralLinearGroup.det g)‖ ≤ _
    rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg a)
    exact (hCe _).trans (mul_le_mul_of_nonneg_left (norm_det_rpow_le_unitHeight e g) hC)

theorem characterBlock_space : (characterBlock hη).space = Submodule.span ℂ {detChar η} := rfl

theorem detChar_one : detChar η 1 = 1 := by
  change η (Matrix.GeneralLinearGroup.det 1) = 1
  rw [map_one, hη.map_one]

theorem detChar_mem_kFinite : detChar η ∈ (characterBlock hη).KFinite := by
  refine ⟨Submodule.mem_span_singleton_self _, (mem_kFiniteVectors_iff _ _ _).mpr ?_⟩
  have hle : Submodule.span ℂ (Set.range fun k : unitaryCompact F 1 =>
      R (k : Langlands.GeneralLinear 1 F) (detChar η)) ≤ Submodule.span ℂ {detChar η} := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    show R (k : Langlands.GeneralLinear 1 F) (detChar η) ∈ _
    rw [rightTranslation_detChar hη]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  exact Submodule.finiteDimensional_of_le hle

theorem kFinite_characterBlock :
    (characterBlock hη).KFinite = Submodule.span ℂ {detChar η} := by
  apply le_antisymm
  · exact fun f hf => hf.1
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact detChar_mem_kFinite hη

/-- Every vector of the block is `v(g) = η(det g) v(1)`. -/
theorem characterBlock_apply (v : (characterBlock hη).KFinite) (g : Langlands.GeneralLinear 1 F) :
    v.val g = η (Matrix.GeneralLinearGroup.det g) * v.val 1 := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp v.2.1
  rw [← ha]
  change a * detChar η g = detChar η g * (a * detChar η 1)
  rw [detChar_one hη]
  ring

theorem detChar_ne_zero : detChar η ≠ 0 := by
  intro h
  have := congrFun h 1
  rw [detChar_one hη] at this
  exact one_ne_zero this

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The block of a character is irreducible and admissible. -/
theorem isIrreducibleAdmissible_characterBlock :
    (characterBlock hη).IsIrreducibleAdmissible := by
  have hrank : Module.finrank ℂ (characterBlock hη).KFinite = 1 := by
    rw [kFinite_characterBlock hη, finrank_span_singleton (detChar_ne_zero hη)]
  have : FiniteDimensional ℂ (characterBlock hη).KFinite :=
    Module.finite_of_finrank_eq_succ hrank
  refine ⟨⟨?_, fun W _ _ => ?_⟩, fun d τ _ => ?_⟩
  · exact Module.nontrivial_of_finrank_eq_succ hrank
  · rcases eq_or_ne W ⊥ with h | h
    · exact Or.inl h
    · right
      apply Submodule.eq_top_of_finrank_eq
      have hpos : Module.finrank ℂ W ≠ 0 := fun h0 => h (Submodule.finrank_eq_zero.mp h0)
      have hle := Submodule.finrank_le W
      omega
  · infer_instance

end Block

/-! ### Continuous characters of `ℝˣ` and `ℂˣ` -/

/-- A continuous multiplicative function `η` on `Fˣ` with `η 1 = 1` as a continuous character. -/
def toContinuousCharacter (η : Fˣ → ℂ) (hc : Continuous η) (h1 : η 1 = 1)
    (hmul : ∀ a b, η (a * b) = η a * η b) : Fˣ →ₜ* ℂˣ :=
  let m : Fˣ →* ℂ := { toFun := η, map_one' := h1, map_mul' := hmul }
  ⟨m.toHomUnits, by
    refine Units.continuous_iff.mpr ⟨hc, ?_⟩
    have hinv : ∀ x, (((m.toHomUnits x)⁻¹ : ℂˣ) : ℂ) = η x⁻¹ := fun x => by
      rw [← map_inv]
      rfl
    exact (hc.comp continuous_inv).congr (fun x => (hinv x).symm)⟩

theorem toContinuousCharacter_apply (η : Fˣ → ℂ) (hc : Continuous η) (h1 : η 1 = 1)
    (hmul : ∀ a b, η (a * b) = η a * η b) (x : Fˣ) :
    ((toContinuousCharacter η hc h1 hmul x : ℂˣ) : ℂ) = η x := rfl

/-- Over `ℝ`, a continuous multiplicative function with `η 1 = 1` is a smooth character of
polynomial growth. -/
theorem isSmoothCharacter_real (η : ℝˣ → ℂ) (hc : Continuous η) (h1 : η 1 = 1)
    (hmul : ∀ a b, η (a * b) = η a * η b) : IsSmoothCharacter η := by
  obtain ⟨p, c, hpc⟩ := exists_realCharacterParameters (toContinuousCharacter η hc h1 hmul)
  let d : RealCharacterData := ⟨toContinuousCharacter η hc h1 hmul, p, c, hpc⟩
  refine ⟨h1, hmul, ?_, ⟨1, c.re, fun x => ?_⟩⟩
  · exact Langlands.Global.RankinSelbergGlobal.RealPrincipalSeries.contMDiff_realDetCharacter
      (n := 1) d
  · have hx : 0 < |(x : ℝ)| := abs_pos.mpr x.ne_zero
    have h := hpc x
    rw [toContinuousCharacter_apply] at h
    rw [h, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_abs,
      div_self hx.ne', one_pow, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, one_mul,
      Real.norm_eq_abs]

/-- Over `ℂ`, a continuous multiplicative function with `η 1 = 1` is a smooth character of
polynomial growth. -/
theorem isSmoothCharacter_complex (η : ℂˣ → ℂ) (hc : Continuous η) (h1 : η 1 = 1)
    (hmul : ∀ a b, η (a * b) = η a * η b) : IsSmoothCharacter η := by
  obtain ⟨w, c, hwc⟩ := exists_complexCharacterParameters (toContinuousCharacter η hc h1 hmul)
  refine ⟨h1, hmul, ?_, ⟨1, 2 * c.re, fun x => ?_⟩⟩
  · exact Langlands.Archimedean.ComplexDeterminantTwist.contMDiff_detCharacter (n := 1)
      (toContinuousCharacter η hc h1 hmul)
  · have hx : 0 < ‖(x : ℂ)‖ := norm_pos_iff.mpr x.ne_zero
    have h := hwc x
    rw [toContinuousCharacter_apply] at h
    rw [h, norm_mul, norm_zpow, norm_div, Complex.norm_real, norm_norm, div_self hx.ne', one_zpow,
      one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, one_mul]
    simp

end Langlands.NormalizedIntertwining.Archimedean.GLOneBlock
