import Langlands.Endoscopy.GeometricTransfer.KLocal
import Langlands.Endoscopy.GeometricTransfer.KImage
import Langlands.Endoscopy.GeometricTransfer.KSumTransfer
import Langlands.Endoscopy.SimultaneousTransfer.RowRestrictionProof

/-! # Regular rows of the transfer over prescribed supports -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Langlands.Endoscopy.GeometricTransfer
open Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean RealStable

namespace KOrbital.Component
variable {G : GroupScheme (Spec (CommRingCat.of ℝ))} {α : G ≅ G}
  (Y : RealStable) (c : Component α) {O : Set (rationalPoints G)}
  {U : Set Y.points} {L : c.orbital.Q →L[ℂ] Y.SI} (A : c.supportData O U L)

/-- Forget the parameter spaces and keep just the normalized regular rows. -/
def supportRows : c.Rows Y.E := by
  letI := c.affine
  letI := c.affineHom
  letI := c.finiteType
  letI := c.norm
  letI := c.normedSpace
  letI := c.charts
  letI := c.lie
  let a : MatchingSupport c.D c.M c.V c.h O U L := A
  exact ⟨a.N, a.R, a.b⟩

theorem supportRows_transfer :
    (matching Y.S Y.W Y.k Y.T c (supportRows Y c A)).IsTransfer L.toLinearMap :=
  c.supportMatching_transfer A

theorem supportRows_determines
    (hc : ∀ g, Continuous (fun p => ArchIntegrals.stable Y.S Y.W Y.k Y.T p g)) :
    (matching Y.S Y.W Y.k Y.T c (supportRows Y c A)).Determines := by
  let _ := c.affine
  let _ := c.affineHom
  let _ := c.finiteType
  let _ := c.norm
  let _ := c.normedSpace
  let _ := c.charts
  let _ := c.lie
  let a : MatchingSupport c.D c.M c.V c.h O U L := A
  exact ArchIntegrals.determines a.N c.D c.M Y.S c.V Y.W c.h Y.k a.R Y.T a.b hc a.dense

end KOrbital.Component

namespace KDiagram.Fibers.Matching
attribute [local instance] KOrbital.indexFintype
variable {K : MW.KSpace} {C : KOrbital.Data K} {Z : KDiagram C} {s : K.points}
  {F : Z.Fibers s} {L L' : ∀ e, KOrbital.I C →L[ℂ] (Z.upper e).SI} (H : F.Matching L)

def rows (e : Z.E) (i : K.family.Index) : (C i).Rows (Z.upper e).E :=
  KOrbital.Component.supportRows (Z.upper e) (C i) (H.component e i)

private theorem sum (e : Z.E) (x : KOrbital.I C) :
    ∑ i, L e (KOrbital.inject C i (KOrbital.equiv C x i)) = L e x := by
  rw [← map_sum]
  have h := ContinuousLinearMap.sum_comp_single ℂ (fun i => (C i).orbital.Q)
    (KOrbital.equiv C).symm.toContinuousLinearMap (KOrbital.equiv C x)
  exact congrArg (L e) (h.trans ((KOrbital.equiv C).symm_apply_apply x))

/-- Matching on the common regular rows of the K-space. -/
theorem isTransfer (e : Z.E) : (Z.rows H.rows e).IsTransfer (L e).toLinearMap := by
  let T := fun i => (L e).comp (KOrbital.inject C i)
  have he : KOrbital.sumTests C T = L e := by
    apply ContinuousLinearMap.ext
    intro x
    exact (KOrbital.sumTests_apply C T x).trans (sum e x)
  have ht := KOrbital.sumTests_isTransfer C (KOrbital.stableClass K s)
    (F.U (Z.top e)) T (H.component e)
  rw [he] at ht
  exact ht

/-- Density is used before intersecting the regular loci of different components. -/
theorem unique
    (h : ∀ e i, (KOrbital.Component.matching (Z.upper e).S (Z.upper e).W (Z.upper e).k
      (Z.upper e).T (C i) (H.rows e i)).IsTransfer ((L' e).comp (KOrbital.inject C i)).toLinearMap) :
    L' = L := by
  funext e
  apply ContinuousLinearMap.ext
  intro x
  rw [← sum (L := L') e x, ← sum (L := L) e x]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd := KOrbital.Component.supportRows_determines (Z.upper e) (C i)
    (H.component e i) (H.continuous e)
  have ht := KOrbital.Component.supportRows_transfer (Z.upper e) (C i) (H.component e i)
  apply hd.eq_of_eval_eq
  intro j
  exact ((h e i).eval_apply j _).trans (ht.eval_apply j _).symm

theorem eq_of_rows (H' : F.Matching L') (he : H'.rows = H.rows) : L' = L := by
  apply H.unique
  rw [← he]
  exact fun e i => KOrbital.Component.supportRows_transfer (Z.upper e) (C i) (H'.component e i)

/-- Changing the support witnesses while retaining the component rows has no
 effect on the measured transpose. -/
theorem transferGeom_eq_of_rows [Fintype Z.E] (H' : F.Matching L') (he : H'.rows = H.rows) :
    F.transferGeom L' H' = F.transferGeom L H := by
  have hl := H.eq_of_rows H' he
  subst L'
  have h : F.localTests L H' = F.localTests L H := by
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := F.source.model.onto x
    rfl
  unfold transferGeom
  rw [h]

end KDiagram.Fibers.Matching
end Langlands.Endoscopy.GeometricTransfer
