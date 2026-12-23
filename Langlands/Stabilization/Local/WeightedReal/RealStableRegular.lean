import Langlands.Endoscopy.GeometricTransfer.KDiagram

/-! # Regular stable orbital distributions for real auxiliary spaces -/

noncomputable section

open TopologicalSpace Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer Transfer.Archimedean GeometricTransfer ArchIntegrals
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean RealStable

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Local.WeightedReal

variable (Y : RealStable)

/-- The upstairs invariant quotient for the auxiliary central character. -/
abbrev realAuxiliary := upstairs Y.S Y.W Y.k

/-- The stable class written as the union over the rational representatives. -/
def realStableOrbits (p : Regular Y.φ) : Set Y.orbital.X :=
  ⋃ q ∈ (Y.T p).reps, Set.range (fun x => (rationalTwist Y.φ).conj x q.val)

/-- An order-zero estimate on the auxiliary test stages gives continuous regular
orbital forms. Their stable sum belongs to the geometric dual on any semisimple
support containing the indicated orbits. -/
def RealStableRegularStatement : Prop :=
  ∀ (Y : RealStable) (p : Regular Y.φ),
    (∀ K : Compacts Y.points, ∃ (L : Compacts (rationalPoints Y.J)) (c : ℝ),
      0 ≤ c ∧ ∀ f : (aux Y.S Y.W).stage K,
        ‖individual Y.S Y.W Y.k p f.val‖ ≤ c * ‖(aux Y.S Y.W).derivatives f.val [] L‖) ∧
    Continuous ((realAuxiliary Y).tests.eval p) ∧
    ∃ d : Y.SI →L[ℂ] ℂ, d.toLinearMap = Y.orbital.tests.eval p ∧
      d ∈ Y.orbital.supported (realStableOrbits Y p) ∧
      (∀ f : (aux Y.S Y.W).tests, d (Y.orbital.proj f) =
        ∑ q ∈ (Y.T p).reps, individual Y.S Y.W Y.k q f) ∧
      ∀ U : Set Y.points, realStableOrbits Y p ⊆ Y.locus U →
        d ∈ Y.stableOver U ∧
        d.comp (stabilize Y.S Y.W Y.k Y.T) ∈ auxiliaryOver Y.S Y.W Y.k U

#check RealStableRegularStatement

end Langlands.Stabilization.Local.WeightedReal
