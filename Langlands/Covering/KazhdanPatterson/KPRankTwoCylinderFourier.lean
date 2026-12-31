import Langlands.Covering.KazhdanPatterson.KPRankTwoCylinderParseval
import Mathlib.Topology.ContinuousMap.CompactlySupported

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open MeasureTheory
open scoped CompactlySupported ComplexConjugate FourierTransform
namespace Langlands.KazhdanPatterson.RankTwoMoments

variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
local notation "D" => PontryaginDual G
local notation "X" => ℝ × G
local notation "E" => C_c(X, ℂ)

/-- Translate the height and compact variables on the argument of a test. -/
def splitCylinderTranslate (r : ℝ) (a : G) (f : E) : E :=
  let e := (Homeomorph.addRight r).prodCongr (Homeomorph.mulLeft a)
  ⟨⟨f ∘ e, f.continuous.comp e.continuous⟩, f.hasCompactSupport.comp_homeomorph e⟩

theorem splitCylinderTranslate_apply (r : ℝ) (a : G) (f : E) (p : X) :
    splitCylinderTranslate r a f p = f (p.1 + r, a * p.2) := rfl

/-- Eigenvalue of argument translation at the given frequency and compact character. -/
def splitCylinderPhase (χ : D) (s r : ℝ) (a : G) : Circle :=
  χ a * Real.fourierChar (r*s)

omit [IsTopologicalGroup G] in
theorem splitCylinderPhase_mul (χ : D) (s r t : ℝ) (a b : G) :
    splitCylinderPhase χ s (r+t) (a*b) = splitCylinderPhase χ s r a * splitCylinderPhase χ s t b := by
  unfold splitCylinderPhase
  rw [add_mul,map_mul,AddChar.map_add_eq_mul]
  ac_rfl

private theorem real_fourier_const_mul (f : ℝ → ℂ) (c : ℂ) (s : ℝ) :
    𝓕 (fun t => c * f t) s = c * 𝓕 f s := by
  rw [Real.fourier_real_eq,Real.fourier_real_eq,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [Circle.smul_def,Circle.smul_def,smul_eq_mul,smul_eq_mul,mul_left_comm]

private theorem real_fourier_translate (f : ℝ → ℂ) (r s : ℝ) :
    𝓕 (fun t => f (t+r)) s = (Real.fourierChar (r*s) : ℂ) * 𝓕 f s := by
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
    volume (innerₗ ℝ) f r) s
  rw [Circle.smul_def,smul_eq_mul] at h
  rw [mul_comm r s]
  exact h

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

theorem splitCylinderFourier_translate (χ : D) (s r : ℝ) (a : G) (f : E) :
    splitCylinderFourier μ (splitCylinderTranslate r a f) χ s =
      (splitCylinderPhase χ s r a : ℂ) * splitCylinderFourier μ f χ s := by
  have h : splitHeightCoeff μ (splitCylinderTranslate r a f) χ =
      fun t => (χ a : ℂ) * splitHeightCoeff μ f χ (t+r) := by
    funext t
    exact splitCompactCoeff_translate μ (fun x => f (t+r,x)) χ a
  unfold splitCylinderFourier splitCylinderPhase
  rw [h,real_fourier_const_mul,real_fourier_translate,Circle.coe_mul,mul_assoc]

variable [CompactSpace G]

omit [IsTopologicalGroup G] in
private theorem splitHeightCoeff_add (χ : D) (f g : E) :
    splitHeightCoeff μ (f + g : E) χ = splitHeightCoeff μ f χ + splitHeightCoeff μ g χ := by
  have hi (u : E) (t : ℝ) : Integrable (fun x => u (t,x) * conj (χ x : ℂ)) μ :=
    ((u.continuous.comp (continuous_const.prodMk continuous_id)).mul
      (Complex.continuous_conj.comp (continuous_subtype_val.comp χ.continuous))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  funext t
  rw [Pi.add_apply,splitHeightCoeff,splitHeightCoeff,splitHeightCoeff,splitCompactCoeff,
    splitCompactCoeff,splitCompactCoeff,← integral_add (hi f t) (hi g t)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => add_mul (f (t,x)) (g (t,x)) _)

/-- Evaluation of the Fourier transform as a linear functional on compactly supported tests. -/
def splitCylinderFourierMap (χ : D) (s : ℝ) : E →ₗ[ℂ] ℂ where
  toFun f := splitCylinderFourier μ f χ s
  map_add' f g := by
    have hi (u : E) : Integrable (splitHeightCoeff μ u χ) := by
      obtain ⟨h,k⟩ := splitHeightCoeff_regular μ u.continuous u.hasCompactSupport χ
      exact h.integrable_of_hasCompactSupport k
    unfold splitCylinderFourier
    rw [splitHeightCoeff_add]
    exact congrFun (VectorFourier.fourierIntegral_add Real.continuous_fourierChar
      (L := innerₗ ℝ) (innerSL ℝ).continuous₂ (hi f) (hi g)) s
  map_smul' c f := by
    have h : splitHeightCoeff μ (c • f : E) χ = fun t => c * splitHeightCoeff μ f χ t := by
      funext t
      unfold splitHeightCoeff splitCompactCoeff
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_assoc c (f (t,x)) _)
    unfold splitCylinderFourier
    rw [h,real_fourier_const_mul]
    rfl

theorem splitCylinderFourierMap_translate (χ : D) (s r : ℝ) (a : G) (f : E) :
    splitCylinderFourierMap μ χ s (splitCylinderTranslate r a f) =
      (splitCylinderPhase χ s r a : ℂ) * splitCylinderFourierMap μ χ s f :=
  splitCylinderFourier_translate μ χ s r a f

end Langlands.KazhdanPatterson.RankTwoMoments
