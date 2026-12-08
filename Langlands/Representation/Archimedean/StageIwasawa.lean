import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.Measure

/-! # Passing an Iwasawa integration formula through a Levi subgroup -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean.StageIwasawa

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  {X U M K KM : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace M]
  [MeasurableSpace K] [MeasurableSpace KM]

/-- **Iwasawa formula through a Levi subgroup.** Suppose `∫_G f = c_B ∫∫∫ f(β(x) υ(u) κ(k))`
(an Iwasawa formula through a Borel subgroup `β(X) υ(U)`), `∫_M h(ι(m)) = c_M ∫∫ h(β(x) l(j))`
(the Iwasawa formula of the Levi subgroup through the same `β(X)` and compact `l(KM)` with a
probability measure), conjugation by every `l(j)` preserves the image of `μU` under `υ`, and left
translation by every `l(j)` preserves the image of `ν` under `κ`. Then
`c_M ∫_G f = c_B ∫∫∫ f(ι(m) υ(u) κ(k))`. -/
theorem lintegral_levi_stage {β : X → G} {υ : U → G} {ι : M → G} {κ : K → G} {lK : KM → G}
    (hβ : Measurable β) (hυ : Measurable υ) (hι : Measurable ι) (hκ : Measurable κ)
    (hl : Measurable lK)
    {μG : Measure G} {μX : Measure X} {μU : Measure U} {μM : Measure M} {ν : Measure K}
    {νM : Measure KM} [SFinite μX] [SFinite μU] [SFinite μM] [SFinite ν] [IsProbabilityMeasure νM]
    {cB cM : ℝ≥0∞}
    (hB : ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ g, f g ∂μG = cB * ∫⁻ x, ∫⁻ u, ∫⁻ k, f (β x * υ u * κ k) ∂ν ∂μU ∂μX)
    (hM : ∀ h : G → ℝ≥0∞, Measurable h →
      ∫⁻ m, h (ι m) ∂μM = cM * ∫⁻ x, ∫⁻ j, h (β x * lK j) ∂νM ∂μX)
    (hconj : ∀ j (φ : G → ℝ≥0∞), Measurable φ →
      ∫⁻ u, φ (lK j * υ u * (lK j)⁻¹) ∂μU = ∫⁻ u, φ (υ u) ∂μU)
    (htrans : ∀ j (φ : G → ℝ≥0∞), Measurable φ →
      ∫⁻ k, φ (lK j * κ k) ∂ν = ∫⁻ k, φ (κ k) ∂ν)
    (f : G → ℝ≥0∞) (hf : Measurable f) :
    cM * ∫⁻ g, f g ∂μG = cB * ∫⁻ m, ∫⁻ u, ∫⁻ k, f (ι m * υ u * κ k) ∂ν ∂μU ∂μM := by
  -- the function of `g` to which the Levi formula is applied
  let h : G → ℝ≥0∞ := fun g => ∫⁻ u, ∫⁻ k, f (g * υ u * κ k) ∂ν ∂μU
  have hmeas2 : Measurable fun p : G × U × K => f (p.1 * υ p.2.1 * κ p.2.2) :=
    hf.comp ((measurable_fst.mul (hυ.comp (measurable_fst.comp measurable_snd))).mul
      (hκ.comp (measurable_snd.comp measurable_snd)))
  have hh : Measurable h := by
    have h1 : Measurable fun p : G × U => ∫⁻ k, f (p.1 * υ p.2 * κ k) ∂ν := by
      have : Measurable fun q : (G × U) × K => f (q.1.1 * υ q.1.2 * κ q.2) :=
        hf.comp ((measurable_fst.comp measurable_fst |>.mul
          (hυ.comp (measurable_snd.comp measurable_fst))).mul (hκ.comp measurable_snd))
      exact this.lintegral_prod_right'
    exact (h1.comp (measurable_fst.prodMk measurable_snd)).lintegral_prod_right'
  have hstep : ∀ x j, h (β x * lK j) = h (β x) := by
    intro x j
    simp only [h]
    have e1 : ∀ u, ∫⁻ k, f (β x * lK j * υ u * κ k) ∂ν =
        ∫⁻ k, f (β x * (lK j * υ u * (lK j)⁻¹) * κ k) ∂ν := by
      intro u
      have hφ : Measurable fun g : G => f (β x * (lK j * υ u * (lK j)⁻¹) * g) :=
        hf.comp (measurable_const_mul _)
      rw [← htrans j _ hφ]
      congr 1
      funext k
      congr 1
      group
    simp_rw [e1]
    have hφ : Measurable fun g : G => ∫⁻ k, f (β x * g * κ k) ∂ν := by
      have : Measurable fun q : G × K => f (β x * q.1 * κ q.2) :=
        hf.comp ((measurable_const.mul measurable_fst).mul (hκ.comp measurable_snd))
      exact this.lintegral_prod_right'
    exact hconj j (fun g => ∫⁻ k, f (β x * g * κ k) ∂ν) hφ
  calc
    cM * ∫⁻ g, f g ∂μG = cM * (cB * ∫⁻ x, h (β x) ∂μX) := by
      rw [hB f hf]
    _ = cB * (cM * ∫⁻ x, ∫⁻ j, h (β x * lK j) ∂νM ∂μX) := by
      simp_rw [hstep, lintegral_const, measure_univ, mul_one]
      ring
    _ = cB * ∫⁻ m, h (ι m) ∂μM := by rw [hM h hh]
    _ = _ := by
      congr 1

end Langlands.Archimedean.StageIwasawa
