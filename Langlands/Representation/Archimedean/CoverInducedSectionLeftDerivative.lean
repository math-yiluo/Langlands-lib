import Langlands.Representation.Archimedean.CoverInductionInStagesSmoothness
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! # Left Lie differentiation of normalized sections -/

noncomputable section

namespace Langlands.Archimedean

open Function Filter MeasureTheory Multiplicative Set Langlands.RealReductive
open scoped _root_.Topology Interval

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

local notation "γ" => R.coverOneParameter p

variable (D : List ↥R.lieAlgebra → E → W)
  (hc : ∀ w, Continuous (D w))
  (hd : ∀ X w g, HasDerivAt (fun t : ℝ => D w (g * R.coverOneParameter p X (ofAdd t)))
    (D (X :: w) g) 0)

private def leftDerivativeOfRightWord (X : R.lieAlgebra) (w : List ↥R.lieAlgebra) (g : E) : W :=
  D (R.adjoint (p g⁻¹) X :: w) g

include hp hc hd in
private theorem continuous_leftDerivativeOfRightWord (X : R.lieAlgebra) (w : List ↥R.lieAlgebra) :
    Continuous (leftDerivativeOfRightWord R p D X w) := by
  change Continuous (fun g : E => D (R.adjoint (p g⁻¹) X :: w) g)
  simpa only [List.nil_append, List.map_cons, List.map_nil, List.cons_append, id_eq] using
    continuous_coverRightWords_substitution R p hp (fun _ : E => D) (fun _ => hc)
      (fun _ => hd) (x := id) (fun w => hc w)
      (fun Y g => R.adjoint (p g⁻¹) Y)
      (fun Y => (continuous_coverAdjoint R p hp Y).comp continuous_inv) [X] [] w

include hp hd in
private theorem hasDerivAt_leftDerivativeOfRightWord_zero (X : R.lieAlgebra)
    (w : List ↥R.lieAlgebra) (g : E) :
    HasDerivAt (fun t : ℝ => D w (γ X (ofAdd t) * g)) (leftDerivativeOfRightWord R p D X w g) 0 := by
  have he (t : ℝ) : g * γ (R.adjoint (p g⁻¹) X) (ofAdd t) = γ X (ofAdd t) * g := by
    simp only [R.coverOneParameter_apply p hp, ← map_smul, R.coverExp_adjoint p hp, inv_inv]
    group
  simpa only [leftDerivativeOfRightWord, he] using hd (R.adjoint (p g⁻¹) X) w g

private theorem hasDerivAt_translationCurve {S V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (act : ℝ → S → S) (hact : ∀ s t g, act (s - t) (act t g) = act s g)
    {f f' : S → V} (h : ∀ g, HasDerivAt (fun s => f (act s g)) (f' g) 0) (g : S) (t : ℝ) :
    HasDerivAt (fun s => f (act s g)) (f' (act t g)) t := by
  have hg := h (act t g)
  rw [← sub_self t] at hg
  simpa only [Function.comp_def, hact] using hg.comp_sub_const t t

include hp hd in
private theorem hasDerivAt_leftDerivativeOfRightWord (X : R.lieAlgebra)
    (w : List ↥R.lieAlgebra) (g : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => D w (γ X (ofAdd s) * g))
      (leftDerivativeOfRightWord R p D X w (γ X (ofAdd t) * g)) t := by
  refine hasDerivAt_translationCurve (fun s g => γ X (ofAdd s) * g) ?_
    (hasDerivAt_leftDerivativeOfRightWord_zero R p hp D hd X w) g t
  intro s t g
  rw [← mul_assoc, ← map_mul]
  change γ X (ofAdd (s - t + t)) * g = _
  rw [sub_add_cancel]

include hp in
private theorem continuous_coverOneParameter_real (X : R.lieAlgebra) :
    Continuous (fun t : ℝ => γ X (ofAdd t)) := by
  simpa only [R.coverOneParameter_apply p hp, comp_def, Pi.smul_apply', id_eq] using
    (R.continuous_coverExp p hp).comp (continuous_id.smul (continuous_const (y := X)))

private theorem hasDerivAt_swap_mixed {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {A Aleft Aright Amixed : ℝ → ℝ → V}
    (hLeft : ∀ r, HasDerivAt (fun t => A t r) (Aleft 0 r) 0)
    (hRight : ∀ t r, HasDerivAt (A t) (Aright t r) r)
    (hMixed : ∀ t r, HasDerivAt (fun u => Aright u r) (Amixed t r) t)
    (hRightContinuous : ∀ t, Continuous (Aright t))
    (hMixedContinuous : Continuous (uncurry Amixed)) :
    HasDerivAt (Aleft 0) (Amixed 0 0) 0 := by
  have hSlice : Continuous (fun r : ℝ => ((0 : ℝ), r)) :=
    continuous_const.prodMk continuous_id
  have hcont : Continuous (Amixed 0) := hMixedContinuous.comp hSlice
  have hFTC (s t : ℝ) : (∫ r in 0..s, Aright t r) = A t s - A t 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hRight t r)
      ((hRightContinuous t).intervalIntegrable 0 s)
  have he (s : ℝ) : Aleft 0 s - Aleft 0 0 = ∫ r in 0..s, Amixed 0 r := by
    have hCompact := (isCompact_closedBall (0 : ℝ) 1).prod (isCompact_uIcc (a := 0) (b := s))
    obtain ⟨M, hM⟩ := hCompact.exists_bound_of_continuousOn hMixedContinuous.continuousOn
    have hInt := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := 0) (b := s) (F := Aright) (F' := Amixed) (x₀ := 0)
      (bound := fun _ => M) (Metric.closedBall_mem_nhds 0 one_pos)
      (Eventually.of_forall fun t => (hRightContinuous t).aestronglyMeasurable)
      ((hRightContinuous 0).intervalIntegrable 0 s)
      hcont.aestronglyMeasurable
      (Eventually.of_forall fun r hr t ht => hM (t, r) ⟨ht, uIoc_subset_uIcc hr⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun r _ t _ => hMixed t r)).2
    exact ((hLeft s).sub (hLeft 0)).unique
      (hInt.congr_of_eventuallyEq (Eventually.of_forall fun t => (hFTC s t).symm))
  have hInt := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable (0 : ℝ) 0)
    hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  exact (hInt.add_const (Aleft 0 0)).congr_of_eventuallyEq
    (Eventually.of_forall fun s => sub_eq_iff_eq_add.mp (he s))

variable [CompleteSpace W]

include hp hc hd in
/-- A left derivative commutes with right differentiation of a smooth word family. -/
private theorem hasDerivAt_right_of_leftDerivativeOfRightWord (X Y : R.lieAlgebra)
    (w : List ↥R.lieAlgebra) (g : E) :
    HasDerivAt (fun s : ℝ => leftDerivativeOfRightWord R p D X w (g * γ Y (ofAdd s)))
      (leftDerivativeOfRightWord R p D X (Y :: w) g) 0 := by
  let x (t r : ℝ) := γ X (ofAdd t) * (g * γ Y (ofAdd r))
  have hx : Continuous (uncurry x) :=
    ((continuous_coverOneParameter_real R p hp X).comp continuous_fst).mul
      (continuous_const.mul ((continuous_coverOneParameter_real R p hp Y).comp continuous_snd))
  have hRight (t r : ℝ) : HasDerivAt (fun s => D w (x t s)) (D (Y :: w) (x t r)) r := by
    have hact (s u : ℝ) (a : E) :
        (a * γ Y (ofAdd u)) * γ Y (ofAdd (s - u)) = a * γ Y (ofAdd s) := by
      rw [mul_assoc, ← map_mul]
      change a * γ Y (ofAdd (u + (s - u))) = _
      rw [add_comm u, sub_add_cancel]
    simpa only [x, mul_assoc] using
      hasDerivAt_translationCurve (fun s a => a * γ Y (ofAdd s)) hact
        (hd Y w) (γ X (ofAdd t) * g) r
  have h := hasDerivAt_swap_mixed
    (A := fun t r => D w (x t r))
    (Aleft := fun _ r => leftDerivativeOfRightWord R p D X w (g * γ Y (ofAdd r)))
    (Aright := fun t r => D (Y :: w) (x t r))
    (Amixed := fun t r => leftDerivativeOfRightWord R p D X (Y :: w) (x t r))
    (fun r => hasDerivAt_leftDerivativeOfRightWord_zero R p hp D hd X w (g * γ Y (ofAdd r)))
    hRight
    (fun t r => hasDerivAt_leftDerivativeOfRightWord R p hp D hd X (Y :: w) (g * γ Y (ofAdd r)) t)
    (fun t => (hc (Y :: w)).comp (continuous_const.mul
      (continuous_const.mul (continuous_coverOneParameter_real R p hp Y))))
    ((continuous_leftDerivativeOfRightWord R p hp D hc hd X (Y :: w)).comp hx)
  simpa only [x, ofAdd_zero, map_one, mul_one, one_mul] using h

variable {R} (P : ParabolicPair R)
  (τ : P.coverM p →* (W →L[ℂ] W)) {ν : P.ComplexDual}

/-- Differentiation along an infinitesimal left translation preserves normalized
smooth induction. -/
def coverInducedSectionLeftDerivative (X : R.lieAlgebra) (F : P.inducedSmooth p τ ν) :
    P.inducedSmooth p τ ν := by
  let D := fun w => iteratedRightDerivative (R.coverOneParameter p) w F.val
  obtain ⟨hc, hd⟩ := sectionRightWord_spec p P τ F
  refine ⟨leftDerivativeOfRightWord R p D X [],
    ⟨⟨leftDerivativeOfRightWord R p D X, rfl,
      continuous_leftDerivativeOfRightWord R p hp D hc hd X,
      hasDerivAt_right_of_leftDerivativeOfRightWord R p hp D hc hd X⟩, ?_⟩⟩
  intro g m A n
  let c := Complex.exp (-(ν A + (P.rho A : ℂ)))
  have hL := hasDerivAt_leftDerivativeOfRightWord_zero R p hp D hd X []
    (g * (m : E) * P.coverA p A * (n : E))
  have hR := ((τ m⁻¹).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_leftDerivativeOfRightWord_zero R p hp D hd X [] g)
  refine hL.unique ((hR.const_smul c).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
  change F.val (γ X (ofAdd t) * (g * (m : E) * P.coverA p A * (n : E))) =
    c • τ m⁻¹ (F.val (γ X (ofAdd t) * g))
  simpa only [c, mul_assoc] using F.property.2 (γ X (ofAdd t) * g) m A n

/-- The left derivative inserted into the section space is the derivative along
the lifted left exponential curve. -/
theorem hasDerivAt_coverInducedSectionLeftDerivative (X : R.lieAlgebra) (F : P.inducedSmooth p τ ν)
    (g : E) :
    HasDerivAt (fun t : ℝ => F.val (R.coverOneParameter p X (ofAdd t) * g))
      ((coverInducedSectionLeftDerivative p P τ (hp := hp) X F).val g) 0 :=
  hasDerivAt_leftDerivativeOfRightWord_zero R p hp _
    (sectionRightWord_spec p P τ F).2 X [] g

/-- A right word of a left-differentiated section is the left derivative of
the corresponding right word, computed by conjugating the direction at `g`. -/
theorem iteratedRightDerivative_coverInducedSectionLeftDerivative (X : R.lieAlgebra)
    (F : P.inducedSmooth p τ ν) (w : List ↥R.lieAlgebra) (g : E) :
    iteratedRightDerivative γ w (coverInducedSectionLeftDerivative p P τ (hp := hp) X F).val g =
      iteratedRightDerivative γ (R.adjoint (p g⁻¹) X :: w) F.val g := by
  obtain ⟨hc, hd⟩ := sectionRightWord_spec p P τ F
  induction w generalizing g with
  | nil => rfl
  | cons Y w ih =>
      let D := fun v => iteratedRightDerivative γ v F.val
      have h := (hasDerivAt_right_of_leftDerivativeOfRightWord R p hp D hc hd X Y w g).deriv
      change deriv (fun s : ℝ => iteratedRightDerivative γ w
        (coverInducedSectionLeftDerivative p P τ (hp := hp) X F).val (g * γ Y (ofAdd s))) 0 = _
      simp only [ih]
      exact h

end Langlands.Archimedean
