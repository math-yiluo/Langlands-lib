import Langlands.Representation.RealReductive.UnitaryLieChamberJets
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Differentiation of unitary Lie orbital chamber jets

On the closure of an ordered chamber the derivative of each extended
angular jet is the next jet, with its first argument curried.
-/

open Filter Function MeasureTheory MeasureTheory.Measure Set Topology
open scoped ContDiff Matrix.Norms.Operator

namespace Langlands.RealReductive

noncomputable section

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Angles" => TorusAngles ι n
local notation "Orderings" => ι → Equiv.Perm (Fin n)

theorem isOpen_unitaryLieAngleChamber (w : Orderings) :
    IsOpen (unitaryLieAngleChamber w) := by
  have he : unitaryLieAngleChamber w = ⋂ (i : ι) (a : Fin n) (b : Fin n) (_ : a < b),
      {θ : Angles | θ (i, w i a) < θ (i, w i b)} := by
    ext θ
    simp only [unitaryLieAngleChamber, StrictMono, Set.mem_ofPred_eq, mem_iInter]
  rw [he]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun a =>
    isOpen_iInter_of_finite fun b => isOpen_iInter_of_finite fun _ => ?_
  exact isOpen_lt (continuous_apply _) (continuous_apply _)

theorem unitaryLieChamberJet_eq_iteratedFDeriv (μ : Measure G) [IsHaarMeasure μ]
    {F : A → ℂ} (hF : ContDiff ℝ ∞ F) (hS : HasCompactSupport F)
    {w : Orderings} (k : ℕ) {x : Angles} (hx : x ∈ unitaryLieAngleChamber w) :
    unitaryLieChamberJet μ F w k x = iteratedFDeriv ℝ k (unitaryWeightedLieOrbital μ F) x := by
  have hopen := isOpen_unitaryLieAngleChamber w
  have hs : ContDiffAt ℝ ∞ (unitaryWeightedLieOrbital μ F) x :=
    contDiffAt_unitaryWeightedLieOrbital μ hF hS (unitaryLieAngleChamber_subset_regular w hx)
  have ht := ((hs.iteratedFDeriv_right (m := (0 : ℕ∞ω)) (i := k) (by simp)).continuousAt
    : ContinuousAt (iteratedFDeriv ℝ k (unitaryWeightedLieOrbital μ F)) x)
  rw [ContinuousAt, ← hopen.nhdsWithin_eq hx] at ht
  have : NeBot (𝓝[unitaryLieAngleChamber w] x) := mem_closure_iff_nhdsWithin_neBot.mp
    (subset_closure hx)
  exact tendsto_nhds_unique
    (tendsto_unitaryLieChamberJet μ hF hS w k (subset_closure hx)) ht

/-- In directions within the chamber closure, the derivative of an
extended angular jet is given by the next extended jet. -/
theorem hasFDerivWithinAt_unitaryLieChamberJet (μ : Measure G) [IsHaarMeasure μ]
    {F : A → ℂ} (hF : ContDiff ℝ ∞ F) (hS : HasCompactSupport F)
    (w : Orderings) (k : ℕ) {x : Angles} (hx : x ∈ closure (unitaryLieAngleChamber w)) :
    HasFDerivWithinAt (unitaryLieChamberJet μ F w k)
      (unitaryLieChamberJet μ F w (k + 1) x).curryLeft
      (closure (unitaryLieAngleChamber w)) x := by
  let s := unitaryLieAngleChamber w
  let f := unitaryWeightedLieOrbital μ F
  have hopen : IsOpen s := isOpen_unitaryLieAngleChamber w
  have heq : EqOn (unitaryLieChamberJet μ F w k) (iteratedFDeriv ℝ k f) s :=
    fun _ hy => unitaryLieChamberJet_eq_iteratedFDeriv μ hF hS k hy
  have hdiff (y : Angles) (hy : y ∈ s) :
      DifferentiableAt ℝ (iteratedFDeriv ℝ k f) y := by
    have h := contDiffAt_unitaryWeightedLieOrbital μ hF hS
      (unitaryLieAngleChamber_subset_regular w hy)
    exact (h.iteratedFDeriv_right (m := (1 : ℕ∞ω)) (i := k) (by simp)).differentiableAt_one
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => ((hdiff y hy).congr_of_eventuallyEq
      (heq.eventuallyEq_of_mem (hopen.mem_nhds hy))).differentiableWithinAt)
    (convex_unitaryLieAngleChamber w) hopen ?_ ?_
  · intro y hy
    refine (tendsto_unitaryLieChamberJet μ hF hS w k hy).congr' ?_
    exact eventually_mem_nhdsWithin.mono fun z hz => (heq hz).symm
  · let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Angles) ℂ
    refine ((e.continuous.tendsto _).comp
      (tendsto_unitaryLieChamberJet μ hF hS w (k + 1) hx)).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin (s := s)] with y hy
    change e (iteratedFDeriv ℝ (k + 1) f y) = fderiv ℝ (unitaryLieChamberJet μ F w k) y
    rw [← Function.comp_apply (f := ⇑e), ← fderiv_iteratedFDeriv]
    exact (heq.eventuallyEq_of_mem (hopen.mem_nhds hy)).fderiv_eq.symm

/-- A chamber jet evaluated on a fixed list of directions. -/
def unitaryLieChamberDirectionalJet (μ : Measure G) (F : A → ℂ) (w : Orderings)
    {k : ℕ} (v : Fin k → Angles) (x : Angles) : ℂ :=
  unitaryLieChamberJet μ F w k x v

theorem hasFDerivWithinAt_unitaryLieChamberDirectionalJet (μ : Measure G) [IsHaarMeasure μ]
    {F : A → ℂ} (hF : ContDiff ℝ ∞ F) (hS : HasCompactSupport F)
    (w : Orderings) {k : ℕ} (v : Fin k → Angles) {x : Angles}
    (hx : x ∈ closure (unitaryLieAngleChamber w)) :
    HasFDerivWithinAt (unitaryLieChamberDirectionalJet μ F w v)
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Angles) ℂ v).comp
        (unitaryLieChamberJet μ F w (k + 1) x).curryLeft)
      (closure (unitaryLieAngleChamber w)) x := by
  let e := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Angles) ℂ v
  exact e.hasFDerivAt.comp_hasFDerivWithinAt x (hasFDerivWithinAt_unitaryLieChamberJet μ hF hS w k hx)

end

end Langlands.RealReductive
