import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanArchCancellation
import Langlands.Global.AdelicLocalApproximation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Filter Set Metric
open scoped _root_.Topology NNReal ENNReal Classical

variable (F : Type) [Field F] [NumberField F] (w : InfinitePlace F)
local notation "A" => Adeles F
local notation "L" => InfiniteCompletion F w
private local instance : SecondCountableTopology (Adeles F) := adeles_secondCountableTopology F
private local instance : T2Space (Adeles F) := adeles_t2Space F
private local instance : MeasurableSpace (InfiniteCompletion F w) := borel _
private local instance : BorelSpace (InfiniteCompletion F w) := ⟨rfl⟩
private local instance : ProperSpace (InfiniteCompletion F w) := by
  let : NontriviallyNormedField (InfiniteCompletion F w) :=
    Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
  exact ProperSpace.of_locallyCompactSpace (InfiniteCompletion F w)
private local instance : LocallyCompactSpace (Adeles F) := adeles_locallyCompactSpace F
private local instance : SecondCountableTopology (InfiniteCompletion F w) :=
  infiniteCompletion_secondCountableTopology F w
local notation "P" => infiniteProjection F w

/-- Insert a single additive coordinate into the adèles, with zeros elsewhere. -/
def jordanInsert : L →+ A := HeckeFunctionalEquation.infiniteAdditiveInclusion F w
local notation "J" => jordanInsert F w

@[fun_prop] theorem continuous_jordanInsert : Continuous (J) :=
  HeckeFunctionalEquation.continuous_infiniteAdditiveInclusion F w

@[simp] theorem infiniteProjection_jordanInsert (z : L) : P (J z) = z :=
  AdelicLocalApproximation.infiniteProjection_infiniteAdditiveInclusion F w z

/-- Dilating a point with local coordinate one parametrizes the additive fibre. -/
theorem jordanDilation_add_insert (x : A) (z : L) :
    jordanDilation F w z * (x + J (1 - P x)) = x + J (z - P x) := by
  refine Prod.ext ?_ (one_mul _)
  funext v
  change Pi.mulSingle w z v * (x.1 v + Pi.single w (1 - x.1 w) v) =
    x.1 v + Pi.single w (z - x.1 w) v
  by_cases hv : v = w
  · subst v
    simp
  · simp [Pi.mulSingle_eq_of_ne hv,Pi.single_eq_of_ne hv]

variable [MeasurableSpace (Adeles F)] [BorelSpace (Adeles F)]
    (μ : Measure (Adeles F)) [IsAddHaarMeasure μ]
    (σ : Measure (InfiniteCompletion F w)) [IsAddHaarMeasure σ]

private theorem preserve_insert :
    MeasurePreserving (fun q : A × L => (q.1 + J q.2, q.2 - P (q.1 + J q.2)))
      (μ.prod σ) (μ.prod σ) := by
  have h₁ : MeasurePreserving (fun q : L × A => (q.1, q.2 + J q.1)) (σ.prod μ) (σ.prod μ) :=
    MeasurePreserving.skew_product (g := fun z x => x + J z) (MeasurePreserving.id σ)
      (measurable_snd.add ((continuous_jordanInsert F w).measurable.comp measurable_fst))
      (Eventually.of_forall fun z => map_add_right_eq_self μ (J z))
  have h₂ : MeasurePreserving (fun q : A × L => (q.1, q.2 - P q.1)) (μ.prod σ) (μ.prod σ) :=
    MeasurePreserving.skew_product (g := fun x z => z - P x) (MeasurePreserving.id μ)
      (measurable_snd.sub ((continuous_infiniteProjection F w).measurable.comp measurable_fst))
      (Eventually.of_forall fun x => by simp only [sub_eq_add_neg]; exact map_add_right_eq_self σ _)
  exact h₂.comp (measurePreserving_swap.comp (h₁.comp measurePreserving_swap))

/-- One-place additive cancellation suffices for vanishing of an adèlic integral. -/
theorem integral_eq_zero_of_jordanInsert {f : A → ℂ} (hi : Integrable f μ)
    (h : ∀ x : A, (∫ z, f (x + J z) ∂σ) = 0) : (∫ x, f x ∂μ) = 0 := by
  let B := ball (0 : L) 1
  let φ := B.indicator fun _ => (1 : ℂ)
  have hb : σ B < ∞ := (measure_mono ball_subset_closedBall).trans_lt
    (isCompact_closedBall _ _).measure_lt_top
  have hφ : Integrable φ σ := (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const hb.ne)
  have hne : (∫ z, φ z ∂σ) ≠ 0 := by
    have hp : 0 < σ.real B := ENNReal.toReal_pos (measure_ball_pos σ _ one_pos).ne' hb.ne
    unfold φ
    rw [integral_indicator_const _ measurableSet_ball,Complex.real_smul,mul_one]
    exact_mod_cast hp.ne'
  let g := fun q : A × L => f q.1 * φ q.2
  let T := fun q : A × L => (q.1 + J q.2, q.2 - P (q.1 + J q.2))
  have ht : MeasurePreserving T (μ.prod σ) (μ.prod σ) := preserve_insert F w μ σ
  have hg : Integrable g (μ.prod σ) := hi.mul_prod hφ
  have e : (∫ q, (g ∘ T) q ∂μ.prod σ) = ∫ q, g q ∂μ.prod σ := by
    have hm : AEStronglyMeasurable g ((μ.prod σ).map T) := ht.map_eq.symm ▸ hg.aestronglyMeasurable
    exact (integral_map ht.measurable.aemeasurable hm).symm.trans (by rw [ht.map_eq])
  apply (mul_eq_zero.mp (show (∫ x, f x ∂μ) * (∫ z, φ z ∂σ) = 0 from ?_)).resolve_right hne
  rw [← integral_prod_mul,← e,integral_prod _ (ht.integrable_comp_of_integrable hg)]
  simp only [Function.comp_apply,g,T,map_add,infiniteProjection_jordanInsert,
    show ∀ z y : L, z - (y + z) = -y by intros; abel,integral_mul_const,h,zero_mul,integral_zero]

/-- On any parameter slice, local dilation cancellation implies global additive cancellation. -/
theorem integral_eq_zero_of_jordanArchCancellation {X : Type} {f : A × X → ℂ}
    (h : JordanArchCancellation F w σ f) (k : X) (hi : Integrable (fun x => f (x,k)) μ) :
    (∫ x, f (x,k) ∂μ) = 0 := by
  apply integral_eq_zero_of_jordanInsert F w μ σ hi
  intro x
  have hy : P (x + J (1 - P x)) ≠ 0 := by simp
  have he := (h _ hy k).2
  simp_rw [jordanDilation_add_insert] at he
  exact (integral_sub_right_eq_self (fun z => f (x + J z,k)) (P x) (μ := σ)).symm.trans he

end Langlands.KazhdanPatterson.RankTwoMoments
