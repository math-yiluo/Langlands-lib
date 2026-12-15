import Langlands.Covering.KazhdanPatterson.KPRankTwoWeylLine
import Langlands.Global.AdelicRelativeSpectralTransformRange
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff
set_option autoImplicit false
set_option maxHeartbeats 900000

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.Global Langlands.Global.AdelicGroupPoints
local notation "X₁" => (Fin 1 → ℝ)
local notation "σ" => spectralMeasure 1
local notation "ω" => (((Fintype.card Bool : ℝ≥0∞)⁻¹) • spectralMeasure 1)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (A : Bool → X₁ → E →L[ℂ] E) (v : E)

/-- The sum over both Weyl elements of the transport of `c(x) v`. -/
def reflectedTest (c : X₁ → ℂ) (x : X₁) : E :=
  ∑ b : Bool, c (lineAction b x) • A b (lineAction b x) v

omit [InnerProductSpace ℂ E] in
private theorem full_memLp (R : Lp E 2 ω) : MemLp R 2 σ := by
  have h := (Lp.memLp R).smul_measure (c := (2 : ℝ≥0∞)) (by simp)
  norm_num [smul_smul, ENNReal.mul_inv_cancel] at h
  exact h

private theorem neg_preserves : MeasurePreserving (fun x : X₁ => -x) σ σ := by
  refine ⟨measurable_neg, ?_⟩
  unfold spectralMeasure
  rw [Measure.map_smul, (Measure.measurePreserving_neg volume).map_eq]
  exact measurable_neg.aemeasurable

variable (R : Lp E 2 ω)
  (hA : ∀ b x v w, inner ℂ (A b x v) (A b x w) = inner ℂ v w)
  (hR : ∀ b, ∀ᵐ x ∂σ, R (lineAction b x) = A b x (R x))

include hA hR in
theorem integral_inner_reflectedTest {c : X₁ → ℂ} (hc : Continuous c) (hs : HasCompactSupport c) :
    (∫ x, inner ℂ (R x) (reflectedTest A v c x) ∂ω) = ∫ x, c x * inner ℂ (R x) v ∂σ := by
  have := isFiniteMeasureOnCompacts_spectralMeasure 1
  let u := fun x => c x * inner ℂ (R x) v
  have hu : Integrable u σ :=
    (((full_memLp R).inner_const (𝕜 := ℂ) v).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hc hs
  have he : (fun x => inner ℂ (R x) (reflectedTest A v c x)) =ᵐ[σ] fun x => u x + u (-x) := by
    filter_upwards [hR false, neg_preserves.quasiMeasurePreserving.ae (hR true)] with x h₀ h₁
    change R x = A false x (R x) at h₀
    change R (- -x) = A true (-x) (R (-x)) at h₁
    rw [neg_neg] at h₁
    have e₀ := (congrArg (fun z => inner ℂ z (A false x v)) h₀).trans (hA false x (R x) v)
    have e₁ := (congrArg (fun z => inner ℂ z (A true (-x) v)) h₁).trans (hA true (-x) (R (-x)) v)
    simp only [reflectedTest, Fintype.sum_bool, lineAction, id_eq, inner_add_right, inner_smul_right,
      e₀, e₁, u, add_comm]
  have hn : Integrable (fun x => u (-x)) σ := neg_preserves.integrable_comp_of_integrable hu
  rw [integral_smul_measure, integral_congr_ae he,
    integral_add hu hn,
    neg_preserves.integral_comp (Homeomorph.neg X₁).measurableEmbedding u]
  norm_num [ENNReal.toReal_inv, Complex.real_smul, u]
  ring

include hA hR in
/-- Smooth scalar tests against the Weyl sum identify each coefficient a.e. -/
theorem ae_lineCoefficient {κ : ℂ} {g : X₁ → ℂ} (hg : LocallyIntegrable g σ)
    (ht : ∀ c : X₁ → ℂ, ContDiff ℝ (⊤ : ℕ∞) c → HasCompactSupport c →
      κ * (∫ x, inner ℂ (R x) (reflectedTest A v c x) ∂ω) = ∫ x, c x * g x ∂σ) :
    ∀ᵐ x ∂σ, κ * inner ℂ (R x) v = g x := by
  have := isFiniteMeasureOnCompacts_spectralMeasure 1
  have hl := (((full_memLp R).inner_const (𝕜 := ℂ) v).const_mul κ).locallyIntegrable (by norm_num)
  refine ae_eq_of_integral_contDiff_smul_eq hl hg ?_
  intro c hc hs
  have hc' : ContDiff ℝ (⊤ : ℕ∞) (fun x => (c x : ℂ)) := Complex.ofRealCLM.contDiff.comp hc
  have hs' : HasCompactSupport (fun x => (c x : ℂ)) := hs.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have h := ht _ hc' hs'
  rw [integral_inner_reflectedTest A v R hA hR hc'.continuous hs', ← integral_const_mul] at h
  simp only [Complex.real_smul, mul_left_comm (↑(c _)) κ]
  exact h

end Langlands.KazhdanPatterson.RankTwoMoments
