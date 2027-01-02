import Langlands.Endoscopy.GeometricTransfer.ArchStableCovariance
import Langlands.Endoscopy.GeometricTransfer.KTargetLeading

/-! # Detecting invariant cuspidal targets on real elliptic rows -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
namespace Langlands.Endoscopy.GeometricTransfer
open SimultaneousTransfer Transfer.Archimedean RealCusp
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean RealStable

namespace RealStable
variable (Y : RealStable)

/-- Stable translation in the quotient with the auxiliary inverse character. -/
theorem eval_translate (hs : Y.S.Coherent) {p q : Regular Y.φ} (c : rationalPoints Y.E.C.toGrp)
    (hc : geometricConjugate Y.φ (Y.E.includeCenter c * p.val) q.val) (x : Y.SI) :
    Y.orbital.tests.eval q x = ((Y.S.χ c)⁻¹ : ℂˣ).val * Y.orbital.tests.eval p x := by
  obtain ⟨g, rfl⟩ := Y.orbital.proj_surjective x
  exact ArchIntegrals.stable_translate Y.S Y.W Y.k hs p q Y.T Y.T c hc g

end RealStable

namespace KDiagram
open RealStable
universe t
variable {K : MW.KSpace} {C : KOrbital.Data K} {Z : KDiagram C} {m : Z.diagram.Rows}
  (X : Coordinates.{0,0,0,t} Z.diagram m)

/-- Rows determined by the elliptic coordinates on invariant cuspidal families.
This includes the two kinds of proper restrictions, rows killed by isotropy,
and all iterated transports by automorphisms with scalar factors. -/
inductive CuspRow : ∀ e : Z.E, Regular (Z.upper e).φ → Prop where
  | elliptic (a : X.Fibre) (j : X.J a) : CuspRow (X.row a j).1 (X.row a j).2.val
  | relevant (e : Z.E) (r : Z.Relevant e) {p q}
      (h : Reads (Z.restrict e r).toLinearMap p q) : CuspRow e q
  | irrelevant (e : Z.E) (r : Z.Irrelevant e) {p q}
      (h : Reads (Z.auxRestrict e r).toLinearMap p q) : CuspRow e q
  | isotropy (e : Z.E) (g : Z.aut (Z.top e)) (q : Regular (Z.upper e).φ) (b : ℂ) (hb : b ≠ 1)
      (h : ∀ x, (Z.upper e).orbital.tests.eval q (g.val x) =
        b * (Z.upper e).orbital.tests.eval q x) : CuspRow e q
  | move {e : Z.E} (g : Z.aut (Z.top e)) {p q}
      (h : Reads g.val.toLinearMap q p) (hp : CuspRow e p) : CuspRow e q

variable {X} {e : Z.E} {p q : Regular (Z.upper e).φ}

theorem CuspRow.translate (h : CuspRow X e p) (hs : (Z.upper e).S.Coherent)
    (c : rationalPoints (Z.upper e).E.C.toGrp)
    (hc : geometricConjugate (Z.upper e).φ ((Z.upper e).E.includeCenter c * p.val) q.val) :
    CuspRow X e q :=
  .move 1 ⟨_, (Z.upper e).eval_translate hs c hc⟩ h

theorem CuspRow.eq {y z : Z.diagram.Elliptic} (hy : y ∈ Z.diagram.cuspidalTarget)
    (hz : z ∈ Z.diagram.cuspidalTarget) (he : X.values y = X.values z) (h : CuspRow X e q) :
    (Z.upper e).orbital.tests.eval q (y e) = (Z.upper e).orbital.tests.eval q (z e) := by
  have fy (a : Z.E) (g : Z.aut (Z.top a)) : g.val (y a) = y a :=
    (Submodule.mem_pi.mp hy a (Set.mem_univ a)).2 g.val g.property
  have fz (a : Z.E) (g : Z.aut (Z.top a)) : g.val (z a) = z a :=
    (Submodule.mem_pi.mp hz a (Set.mem_univ a)).2 g.val g.property
  have cy (a : Z.E) := (Z.mem_stableCuspidal a _).mp (Submodule.mem_pi.mp hy a (Set.mem_univ a)).1
  have cz (a : Z.E) := (Z.mem_stableCuspidal a _).mp (Submodule.mem_pi.mp hz a (Set.mem_univ a)).1
  induction h with
  | elliptic a j => exact congrFun (congrFun he a) j
  | relevant a r h =>
    obtain ⟨b, hb⟩ := h
    apply mul_left_cancel₀ b.ne_zero
    rw [← hb, ← hb, ContinuousLinearMap.coe_coe, (cy a).1 r, (cz a).1 r]
  | irrelevant a r h =>
    obtain ⟨b, hb⟩ := h
    apply mul_left_cancel₀ b.ne_zero
    rw [← hb, ← hb, ContinuousLinearMap.coe_coe, (cy a).2 r, (cz a).2 r]
  | isotropy a g r b hb h =>
    have vy := h (y a)
    have vz := h (z a)
    rw [fy] at vy
    rw [fz] at vz
    have zero (u : ℂ) (hu : u = b * u) : u = 0 := by
      by_contra hn
      exact hb (mul_right_cancel₀ hn (hu.symm.trans (one_mul u).symm))
    exact (zero _ vy).trans (zero _ vz).symm
  | move g h _ ih =>
    obtain ⟨b, hb⟩ := h
    rw [← fy _ g, ← fz _ g]
    exact (hb _).trans ((congrArg (fun u => (b : ℂ) * u) ih).trans (hb _).symm)

theorem targetDetect (hc : ∀ e, (Z.upper e).ClosedZeros) (hd : ∀ e, Dense {q | CuspRow X e q})
    (y : Z.diagram.Elliptic) (hy : y ∈ Z.diagram.cuspidalTarget)
    (z : Z.diagram.Elliptic) (hz : z ∈ Z.diagram.cuspidalTarget) (he : X.values y = X.values z) :
    y = z := by
  funext a
  exact (Z.upper a).eq_of_dense (hc a) (hd a) fun _ h => CuspRow.eq hy hz he h

end KDiagram
end Langlands.Endoscopy.GeometricTransfer
