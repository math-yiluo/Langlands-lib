import Langlands.Endoscopy.EllipticSL2.Chi

/-! # The classical elliptic SL₂ factor with variable pinning and a-data -/

noncomputable section

open scoped MatrixGroups QuadraticAlgebra

namespace Langlands.Endoscopy.EllipticSL2

variable {F : Type} [Field F] {d : F} [Fact (¬ IsSquare d)]

/-- The root argument in ΔII for the positive root 2 and a-datum `2ηs`. -/
def rootRatio (s : Fˣ) (z : Torus d) : Extension d :=
  (z.val.val ^ 2 - 1) / (2 * ω * algebraMap F (Extension d) (s : F))

variable [CharZero F]

theorem rootRatio_eq (s : Fˣ) (z : Torus d) :
    rootRatio s z = algebraMap F (Extension d) (z.val.val.im / (s : F)) * z.val.val := by
  have hw : (ω : Extension d) ≠ 0 := eval_omega_ne_zero (AlgHom.id F (Extension d))
  have hs := (map_ne_zero_iff _ (algebraMap F (Extension d)).injective).mpr s.ne_zero
  have hw' : star (ω : Extension d) = -ω := by ext <;> simp
  have h := QuadraticAlgebra.sub_star z.val.val
  rw [hw', sub_neg_eq_add, ← two_mul, Algebra.smul_def] at h
  have hn : z.val.val * star z.val.val = 1 := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, norm_one, map_one]
  rw [rootRatio, div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) hw) hs), map_div₀]
  calc
    _ = (z.val.val - star z.val.val) * z.val.val := by rw [sub_mul, mul_comm (star _), hn, sq]
    _ = _ := by rw [h]; field_simp

theorem rootRatio_ne_zero (s : Fˣ) {z : Torus d} (hz : z.val.val.im ≠ 0) :
    rootRatio s z ≠ 0 := by
  rw [rootRatio_eq]
  exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap F (Extension d)).injective).mpr
    (div_ne_zero hz s.ne_zero)) z.val.ne_zero

variable (χ : (Extension d)ˣ →* ℂˣ) (θ : Torus d →* ℂˣ)

/-- The one-orbit ΔII, defined on the regular locus. -/
def deltaII (s : Fˣ) (z : Torus d) (hz : z.val.val.im ≠ 0) : ℂˣ :=
  χ (Units.mk0 _ (rootRatio_ne_zero s hz))

theorem deltaII_eq (hχ : IsChi d χ) (s : Fˣ) {z : Torus d} (hz : z.val.val.im ≠ 0) :
    (deltaII χ s z hz : ℂ) = normWeight d (z.val.val.im / (s : F)) * (χ z.val : ℂ) := by
  let b : Fˣ := Units.mk0 _ (div_ne_zero hz s.ne_zero)
  have he : Units.mk0 _ (rootRatio_ne_zero s hz) = scalarUnits d b * z.val := by
    exact Units.ext (rootRatio_eq s z)
  rw [deltaII, he, map_mul, Units.val_mul, hχ]
  exact congrArg (· * (χ z.val : ℂ)) (normWeight_unit (d := d) b).symm

theorem deltaII_mul_comparison (hχ : IsChi d χ)
    (hθ : ∀ x, rootParameter χ x * θ (hilbertMap d x) = 1)
    (s : Fˣ) {z : Torus d} (hz : z.val.val.im ≠ 0) :
    (deltaII χ s z hz : ℂ) * (θ z : ℂ) = normWeight d (z.val.val.im / (s : F)) := by
  have he : θ = inverseRestriction χ := (hχ.comparison_iff θ).mp hθ
  rw [deltaII_eq χ hχ s hz, he, mul_assoc]
  change _ * ((χ z.val : ℂ) * (↑(χ z.val)⁻¹ : ℂ)) = _
  rw [Units.mul_inv, mul_one]

open Classical in
/-- Product of the splitting sign, ΔII, the torus comparison and the relative class sign.
The discriminant and the epsilon factor are separate. -/
def pinnedClassical (s t : Fˣ) (z : Torus d) (δ : SL(2, F)) : ℂ :=
  if h : Matches z δ then
    normWeight d (4 * d * ((s : F) * t)) * (deltaII χ s z h.1 : ℂ) * (θ z : ℂ) * classSign z δ
  else 0

/-- Whittaker normalization for the virtual character `1 - κ` and λ-factor `L`. -/
def whittakerClassical (L : ℂ) (s t : Fˣ) (z : Torus d) (δ : SL(2, F)) : ℂ :=
  L⁻¹ * pinnedClassical χ θ s t z δ

theorem pinnedClassical_eq (hl : LocalClasses d) (hχ : IsChi d χ)
    (hθ : ∀ x, rootParameter χ x * θ (hilbertMap d x) = 1)
    (s t : Fˣ) {z : Torus d} {δ : SL(2, F)} (h : Matches z δ) :
    pinnedClassical χ θ s t z δ =
      normWeight d (-1) * normWeight d (t : F) * normWeight d z.val.val.im * classSign z δ := by
  rw [pinnedClassical, dite_eq_left h, mul_assoc _ (↑(deltaII _ _ _ _) : ℂ),
    deltaII_mul_comparison χ θ hχ hθ, normWeight_splitting hl, normWeight_mul hl,
    normWeight_div hl]
  linear_combination normWeight d (-1) * normWeight d (t : F) * normWeight d z.val.val.im *
    classSign z δ * normWeight_sq (d := d) s.ne_zero

theorem pinnedClassical_change (hl : LocalClasses d) (hχ : IsChi d χ)
    (hθ : ∀ x, rootParameter χ x * θ (hilbertMap d x) = 1)
    {χ' : (Extension d)ˣ →* ℂˣ} {θ' : Torus d →* ℂˣ} (hχ' : IsChi d χ')
    (hθ' : ∀ x, rootParameter χ' x * θ' (hilbertMap d x) = 1)
    (s s' t u : Fˣ) (z : Torus d) (δ : SL(2, F)) :
    pinnedClassical χ' θ' s' (u * t) z δ =
      normWeight d (u : F) * pinnedClassical χ θ s t z δ := by
  by_cases h : Matches z δ
  · rw [pinnedClassical_eq χ' θ' hl hχ' hθ' _ _ h, pinnedClassical_eq χ θ hl hχ hθ _ _ h,
      Units.val_mul, normWeight_mul hl]
    ring
  · simp [pinnedClassical, h]

theorem whittakerClassical_rescale (L : ℂ) (hl : LocalClasses d) (hχ : IsChi d χ)
    (hθ : ∀ x, rootParameter χ x * θ (hilbertMap d x) = 1)
    (s t u : Fˣ) (z : Torus d) (δ : SL(2, F)) :
    whittakerClassical χ θ (normWeight d (u : F) * L) s (u * t) z δ =
      whittakerClassical χ θ L s t z δ := by
  have hu : normWeight d (u : F) ≠ 0 := by
    intro he
    have hn := normWeight_sq (d := d) u.ne_zero
    rw [he] at hn
    norm_num at hn
  rw [whittakerClassical, whittakerClassical, pinnedClassical_change χ θ hl hχ hθ hχ hθ,
    mul_inv_rev, mul_assoc L⁻¹, ← mul_assoc ((normWeight d (u : F))⁻¹), inv_mul_cancel₀ hu, one_mul]

theorem whittakerClassical_mul_rootFactor (v : AbsoluteValue F ℝ) (L : ℂ)
    (hl : LocalClasses d) (hχ : IsChi d χ)
    (hθ : ∀ x, rootParameter χ x * θ (hilbertMap d x) = 1)
    (hL : L ^ 2 = normWeight d (-1)) (s t : Fˣ) (z : Torus d) (δ : SL(2, F)) :
    whittakerClassical χ θ L s t z δ * rootFactor v δ = normWeight d (t : F) * factor v L z δ := by
  by_cases h : Matches z δ
  · have hL' : L ≠ 0 := by
      intro he
      have hn := normWeight_sq (d := d) (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0))
      rw [← hL, he] at hn
      norm_num at hn
    have hr : rootFactor v δ = rootFactor v (embed d z) := by rw [rootFactor, rootFactor, h.2]
    rw [whittakerClassical, pinnedClassical_eq χ θ hl hχ hθ s t h, ← hL, factor,
      ite_eq_left h, baseFactor, hr]
    field_simp
  · rw [whittakerClassical, pinnedClassical, dite_eq_right h, factor, ite_eq_right h]
    ring

end Langlands.Endoscopy.EllipticSL2
