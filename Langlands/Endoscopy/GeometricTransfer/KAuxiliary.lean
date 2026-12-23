import Langlands.Endoscopy.GeometricTransfer.RealStableGlue
import Langlands.Endoscopy.GeometricTransfer.ArchAuxiliaryRows
import Langlands.Endoscopy.GeometricTransfer.KChangeMatching

/-! # Real K-space transfer under a change of auxiliary extension -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.KOrbital
open Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean RealStable

variable {Y Z : RealStable} (A : Y.Identification Z)

namespace Component
variable {G : GroupScheme (Spec (CommRingCat.of ℝ))} {α : G ≅ G}
  (c : Component α) (r : c.Rows Y.E) (s : c.Rows Z.E)

def Related (p : Regular Y.φ) (q : Regular Z.φ) : Prop :=
  letI := c.affineHom
  ArchIntegrals.RelatedFactors r.N s.N r.b s.b p q (A.glue.weight p.val q.val)

theorem contribution_auxiliary (hl : Law Y.S c r) (p : c.regular r) (q : c.regular s)
    (hp : Related A c r s p.val q.val) (f : c.orbital.tests.Test) :
    contribution c s q f =
      (A.glue.weight p.val.val q.val.val : ℂ) * contribution c r p f := by
  let := c.affine
  let := c.affineHom
  let := c.finiteType
  let := c.norm
  let := c.normedSpace
  let := c.charts
  let := c.lie
  exact (row Z.S Z.W Z.k Z.T c s q f).symm.trans
    ((ArchIntegrals.row_auxiliary r.N s.N r.b s.b c.D c.M Y.S Z.S c.V Y.W Z.W c.h
      Y.k Z.k r.R s.R Y.T Z.T hl.1 hl.2 p q hp f).trans
      (congrArg ((A.glue.weight p.val.val q.val.val : ℂ) * ·) (row Y.S Y.W Y.k Y.T c r p f)))

end Component

attribute [local instance] indexFintype

variable {K : MW.KSpace} (C : Data K) (R : ∀ i, (C i).Rows Y.E) (P : ∀ i, (C i).Rows Z.E)

/-- Each regular row in the second system admits a common paired row in the first
with the same change of factors on every component. -/
structure RelatedRows : Prop where
  law : ∀ i, Component.Law Y.S (C i) (R i)
  paired : ∀ q : regular C P, ∃ p : regular C R, A.glue.Paired p.val q.val ∧
    ∀ i, Component.Related A (C i) (R i) (P i) p.val q.val

variable (hr : RelatedRows A C R P)

include hr in
theorem row_auxiliary (q : regular C P) :
    ∃ p : regular C R, A.glue.Paired p.val q.val ∧ ∀ f,
      (matching C Z.S Z.W Z.k Z.T P).row q f =
        (A.glue.weight p.val.val q.val.val : ℂ) * (matching C Y.S Y.W Y.k Y.T R).row p f := by
  obtain ⟨p, he, hp⟩ := hr.paired q
  refine ⟨p, he, fun f => ?_⟩
  rw [row Z.S Z.W Z.k Z.T C P q f, row Y.S Y.W Y.k Y.T C R p f, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    Component.contribution_auxiliary A (C i) (R i) (P i) (hr.law i)
      ⟨p.val, p.property i⟩ ⟨q.val, q.property i⟩ (hp i) (f i)

variable (L : I C →L[ℂ] Y.SI) (M : I C →L[ℂ] Z.SI)
  (hl : (matching C Y.S Y.W Y.k Y.T R).IsTransfer L.toLinearMap)
  (hm : (matching C Z.S Z.W Z.k Z.T P).IsTransfer M.toLinearMap)
  (hd : (matching C Z.S Z.W Z.k Z.T P).Determines)

include hr hl hm hd in
theorem transfer_auxiliary (x : I C) : A.tests (L x) = M x :=
  A.glue.transfer Y.k Z.k Y.T Z.T A.covers _ _ (row_auxiliary A C R P hr)
    hd L.toLinearMap M.toLinearMap hl hm x

include hr hl hm hd in
theorem measuredTests_auxiliary (f : I C ⊗[ℂ] Mes C) :
    A.measured (measuredTests C L Y.dh f) = measuredTests C M Z.dh f := by
  apply Z.measuredCoord.injective
  rw [A.measured_apply]
  exact (congrArg A.tests (measuredTests_coord C L Y.dh f)).trans
    ((transfer_auxiliary A C R P hr L M hl hm hd _).trans (measuredTests_coord C M Z.dh f).symm)

variable (O : Set K.points) {U : Set Y.points} {V : Set Z.points}
  (hs : A.glue.Supports U V)
  (hc : ∀ g, Continuous (fun p => ArchIntegrals.stable Y.S Y.W Y.k Y.T p g))
  (B : ∀ i, (C i).supportData (part O i) U (L.comp (inject C i)))

include hr hl hm hd hc B hs in
/-- Support data for the first system suffice to transport the transpose. -/
theorem comp_mem_auxiliary (δ : Z.stableOver V) :
    δ.val.comp M ∈ geomOver C O := by
  have he : δ.val.comp M = (transferOver C O U L hc B (A.dual hs δ)).val := by
    apply ContinuousLinearMap.ext
    intro x
    exact congrArg δ.val (transfer_auxiliary A C R P hr L M hl hm hd x).symm
  rw [he]
  exact (transferOver C O U L hc B (A.dual hs δ)).property

variable (hc' : ∀ g, Continuous (fun p => ArchIntegrals.stable Z.S Z.W Z.k Z.T p g))
  (B' : ∀ i, (C i).supportData (part O i) V (M.comp (inject C i)))

include hr hl hm hd in
theorem transferOver_auxiliary (δ : Z.stableOver V) :
    transferOver C O U L hc B (A.dual hs δ) = transferOver C O V M hc' B' δ := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  exact congrArg δ.val (transfer_auxiliary A C R P hr L M hl hm hd x)

set_option maxHeartbeats 600000 in
include hr hl hm hd in
theorem transferGeom_auxiliary (δ : Z.measuredOver V) :
    transferGeom C O U L hc B Y.dh (A.pull hs δ) = transferGeom C O V M hc' B' Z.dh δ := by
  apply (distCoord C ↥(geomOver C O)).injective
  refine (transferGeom_coord C O U L hc B Y.dh _).trans ?_
  refine Eq.trans ?_ (transferGeom_coord C O V M hc' B' Z.dh δ).symm
  exact (congrArg (transferOver C O U L hc B) (A.pull_apply hs δ)).trans
    (transferOver_auxiliary A C R P hr L M hl hm hd O hs hc B hc' B' (Z.distCoord V δ))

end Langlands.Endoscopy.GeometricTransfer.KOrbital
