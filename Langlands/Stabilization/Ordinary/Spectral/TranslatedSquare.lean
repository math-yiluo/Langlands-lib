import Langlands.Stabilization.Ordinary.Spectral.UnitaryIndependence
import Langlands.Analysis.CompactlySupportedTranslateAverage

/-! # Translated squares of compactly supported tests -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Langlands.Analysis Langlands.TraceFormula.Ordinary
open scoped CompactlySupported ComplexConjugate

namespace Langlands.Stabilization.Ordinary.Spectral

universe u v

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [T2Space H] [MeasurableSpace H] [BorelSpace H]
  (μ : Measure H) [IsFiniteMeasureOnCompacts μ]

/-- Integrate left translates of `f` by `y⁻¹ * g` with weight `conj (f y)`. -/
def translatedSquare (f : C_c(H, ℂ)) (g : H) : C_c(H, ℂ) :=
  compactlySupportedLeftTranslateAverage μ
    ⟨fun y => y⁻¹ * g, continuous_inv.mul continuous_const⟩ (star f) f

omit [T2Space H] in
theorem translatedSquare_apply (f : C_c(H, ℂ)) (g x : H) :
    translatedSquare μ f g x = ∫ y, conj (f y) * f (g⁻¹ * y * x) ∂μ := by
  simp [translatedSquare, CompactlySupportedContinuousMap.star_apply]

variable [SecondCountableTopology H] (M : UnitaryModel.{u,v} H)

private abbrev action : H →* (M.P.space →L[ℂ] M.P.space) :=
  (hilbertAction M).action

omit [IsTopologicalGroup H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] in
private theorem continuous_orbit (x : M.P.space) :
    Continuous (fun y => action M y x) :=
  (M.continuous x.val).subtype_mk _

omit [IsTopologicalGroup H] [T2Space H] in
private theorem integrated_apply (f : C_c(H, ℂ)) (x : M.P.space) :
    M.integrated μ f x = ∫ y, f y • action M y x ∂μ :=
  M.integrated_apply μ f x

omit [T2Space H] in
theorem integrated_adjoint_apply (f : C_c(H, ℂ)) (w : M.P.space) :
    (M.integrated μ f).adjoint w =
      ∫ y, (star f) y • (hilbertAction M).action y⁻¹ w ∂μ := by
  change _ = ∫ y, (star f) y • action M y⁻¹ w ∂μ
  apply ext_inner_left ℂ
  intro z
  have hz : Integrable (fun y => f y • action M y z) μ :=
    (f.continuous.smul (continuous_orbit M z)).integrable_of_hasCompactSupport
      f.hasCompactSupport.smul_right
  have hw : Integrable (fun y => (star f) y • action M y⁻¹ w) μ :=
    ((star f).continuous.smul ((continuous_orbit M w).comp continuous_inv)).integrable_of_hasCompactSupport
      (star f).hasCompactSupport.smul_right
  rw [ContinuousLinearMap.adjoint_inner_right, integrated_apply μ M, ← integral_inner hw,
    ← inner_conj_symm _ w, ← integral_inner hz, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with y
  rw [inner_conj_symm, inner_smul_left, inner_smul_right, CompactlySupportedContinuousMap.star_apply,
    starRingEnd_apply]
  have he : inner ℂ (action M y z) (action M y (action M y⁻¹ w)) =
      inner ℂ z (action M y⁻¹ w) := hilbertAction_unitary M y z (action M y⁻¹ w)
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] at he
  rw [he]

variable [μ.IsMulLeftInvariant]

/-- The integrated operator of a translated square, for a left invariant measure. -/
theorem integrated_translatedSquare (f : C_c(H, ℂ)) (g : H) :
    M.integrated μ (translatedSquare μ f g) =
      (M.integrated μ f).adjoint ∘L (hilbertAction M).action g ∘L M.integrated μ f := by
  ext x : 1
  change _ = (M.integrated μ f).adjoint (action M g (M.integrated μ f x))
  rw [integrated_apply μ M, translatedSquare,
    integral_compactlySupportedLeftTranslateAverage_smul _ _ _ _ μ (action M) (continuous_orbit M),
    integrated_adjoint_apply μ M, integrated_apply μ M]
  simp only [ContinuousMap.coe_mk, map_mul, mul_apply_eq_comp]
  rfl

variable {μ} {s : Set (UnitaryClass.{u,v} H)} {U : Set C_c(H, ℂ)}

/-- Closure under translated squares suffices if the tests act nontrivially
on each selected class and by trace-class operators on all of them. -/
theorem hasTranslatedSquares_of_closed
    (hdetect : ∀ i : s, ∃ f ∈ U, i.val.model.integrated μ f ≠ 0)
    (hclosed : ∀ f ∈ U, ∀ g, translatedSquare μ f g ∈ U)
    (htrace : ∀ i : s, ∀ f ∈ U, i.val.Traceable μ f) :
    HasTranslatedSquares μ s U := by
  intro i
  obtain ⟨f, hf, hn⟩ := hdetect i
  exact ⟨f, hn, fun g => ⟨_, hclosed f hf g, fun j =>
    ⟨htrace j _ (hclosed f hf g), integrated_translatedSquare μ j.val.model f g⟩⟩⟩

end Langlands.Stabilization.Ordinary.Spectral
