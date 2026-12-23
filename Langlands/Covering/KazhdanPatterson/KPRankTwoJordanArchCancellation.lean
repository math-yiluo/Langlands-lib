import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanBoundaryMean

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

/-- The single-place multiplier extended to zero at the selected place. -/
def jordanDilation : L →* A where
  toFun z := (Pi.mulSingle w z,1)
  map_one' := Prod.ext (Pi.mulSingle_one w) rfl
  map_mul' x y := Prod.ext (Pi.mulSingle_mul w x y) (one_mul _).symm

@[fun_prop] theorem continuous_jordanDilation : Continuous (jordanDilation F w) :=
  (continuous_mulSingle w).prodMk continuous_const

theorem jordanDilation_unit (z : Lˣ) :
    jordanDilation F w z.val = (infiniteIdeleInclusion F w z).val := rfl

private theorem dilation_fixed {x : A} (hx : infiniteProjection F w x = 0) (z : L) :
    jordanDilation F w z * x = x := by
  change x.1 w = 0 at hx
  refine Prod.ext ?_ (one_mul _)
  funext v
  change Pi.mulSingle w z v * x.1 v = x.1 v
  by_cases h : v = w
  · subst v
    simp [hx]
  · rw [Pi.mulSingle_eq_of_ne h, one_mul]

variable {X : Type} (σ : Measure (InfiniteCompletion F w))
local notation "D" => jordanDilation F w
local notation "B" => ball (0 : L) 1

/-- Vanishing additive integral along every orbit with nonzero local coordinate. -/
def JordanArchCancellation (f : A × X → ℂ) : Prop :=
  ∀ (x : A), infiniteProjection F w x ≠ 0 → ∀ k : X,
    Integrable (fun z => f (D z * x,k)) σ ∧ (∫ z, f (D z * x,k) ∂σ) = 0

/-- The negative integral over the open unit ball extends the outer integral to
points where the local dilation orbit collapses. -/
def jordanArchPrimitive (f : A × X → ℂ) (p : A × X) : ℂ :=
  -(∫ z in B, f (D z * p.1,p.2) ∂σ)

variable {f : Adeles F × X → ℂ}

theorem jordanArchPrimitive_eq_outer (h : JordanArchCancellation F w σ f)
    {x : A} (hx : infiniteProjection F w x ≠ 0) (k : X) :
    jordanArchPrimitive F w σ f (x,k) = ∫ z in Bᶜ, f (D z * x,k) ∂σ := by
  obtain ⟨hi,he⟩ := h x hx k
  unfold jordanArchPrimitive
  exact neg_eq_of_add_eq_zero_right ((integral_add_compl measurableSet_ball hi).trans he)

theorem jordanArchPrimitive_idele (h : JordanArchCancellation F w σ f)
    (t : Ideles F) (k : X) :
    jordanArchPrimitive F w σ f (t.val,k) = ∫ z in Bᶜ, f (D z * t.val,k) ∂σ :=
  jordanArchPrimitive_eq_outer F w σ h (infiniteIdeleProjection F w t).ne_zero k

variable [TopologicalSpace X]

theorem continuous_jordanArchPrimitive [FirstCountableTopology X] [IsLocallyFiniteMeasure σ]
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Continuous (jordanArchPrimitive F w σ f) := by
  obtain ⟨C,hC⟩ := (hc.isCompact_range hf).bddAbove_image continuous_norm.continuousOn
  unfold jordanArchPrimitive
  apply Continuous.neg
  refine continuous_of_dominated (bound := fun _ => C) (fun p => ?_) (fun p => ?_) ?_ ?_
  · exact (hf.comp (((continuous_jordanDilation F w).mul continuous_const).prodMk
      continuous_const)).aestronglyMeasurable
  · exact Eventually.of_forall fun z => hC (mem_image_of_mem _ (mem_range_self _))
  · exact integrableOn_const ((measure_mono ball_subset_closedBall).trans_lt
      (isCompact_closedBall _ _).measure_lt_top).ne
  · exact Eventually.of_forall fun z => hf.comp
      ((continuous_const.mul continuous_fst).prodMk continuous_snd)

/-- Cancellation confines the support to the closed unit ball acting on the
support closure of the original function. -/
theorem hasCompactSupport_jordanArchPrimitive [T2Space X]
    (hc : HasCompactSupport f) (h : JordanArchCancellation F w σ f) :
    HasCompactSupport (jordanArchPrimitive F w σ f) := by
  let g : L × (A × X) → A × X := fun q => (D q.1 * q.2.1, q.2.2)
  have hg : Continuous g := ((continuous_jordanDilation F w |>.comp continuous_fst).mul
    continuous_snd.fst).prodMk continuous_snd.snd
  apply HasCompactSupport.of_support_subset_isCompact
    (((isCompact_closedBall (0 : L) 1).prod hc).image hg)
  rintro ⟨x,k⟩ hp
  change jordanArchPrimitive F w σ f (x,k) ≠ 0 at hp
  by_cases hx : infiniteProjection F w x = 0
  · have hx' : f (x,k) ≠ 0 := by
      intro hzero
      exact hp (by simp [jordanArchPrimitive,dilation_fixed F w hx,hzero])
    exact ⟨(1,(x,k)),⟨by simp,subset_tsupport f hx'⟩,by simp [g]⟩
  rw [jordanArchPrimitive_eq_outer F w σ h hx] at hp
  obtain ⟨z,hz,hne⟩ := exists_ne_zero_of_setIntegral_ne_zero hp
  have hz' : 1 ≤ ‖z‖ := by simpa [mem_ball] using hz
  have nz : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hz')
  refine ⟨(z⁻¹,(D z * x,k)),⟨?_,subset_tsupport f hne⟩,?_⟩
  · simpa [mem_closedBall] using inv_le_one_of_one_le₀ hz'
  · simp [g,← mul_assoc,← map_mul,inv_mul_cancel₀ nz]

end Langlands.KazhdanPatterson.RankTwoMoments
