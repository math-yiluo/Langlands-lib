import Langlands.Stabilization.Local.TwistedLinks

/-! # Subtracting the compact expansions at a normalized regular orbital mass -/

noncomputable section
open Classical Finset
namespace Langlands.Stabilization.Local.Twisted
open Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted CompactSystem
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M}
  {N : Type} [PartialOrder N] [OrderBot N] [OrderTop N] [Fintype N]
  {C : ComparisonInputs t L} {D : N → LeviChart.{0,0,0}} (S : LinkData C D)

/-- The ordinary link is evaluated at the top. For the endoscopic link,
first put every common regular mass in the Levi transfer image. -/
private def LinkData.pair (src : SourceStabilityLaws.{0})
    (ho : LinkStatement.{0,0,0,0})
    (he : LinkExpansion.EndoscopicLinkStatement.{0,0,0,0,0,0,0,0,0,0,0}) :
    LinkPair D L.L.regular where
  I := S.I
  IE l p := S.IE l (M.tests.eval p.val)
  cI p := S.cI p ⊤
  cIE p := (S.cIE (M.tests.eval p.val)).comp S.top.symm.toLinearMap
  θ l := S.θ l ⊤
  θE := S.θE
  diag := S.diagonal
  diagE := S.diagonalE
  proper := S.proper
  above := S.above
  link p f := by
    have h := ho S.sys (S.J p) (S.cI p) (S.recursion p) S.φ S.off S.θ S.theta
      (fun l => S.I l p) (S.invariant p) ⊤ f
    simpa only [le_top, filter_true] using h
  linkE p f := by
    have hm : M.tests.eval p.val ∈ sourceGeom M := ((src M X).1 L).1 (((src M X).1 L).2 p)
    have ht : LinearMap.range C.E.transfer = sourceGeom M := C.E.image
    rw [← ht] at hm
    obtain ⟨f, rfl⟩ := S.top.surjective f
    change S.cIE (M.tests.eval p.val) (S.top.symm (S.top f)) = _
    rw [S.top.symm_apply_apply]
    exact (he.2 ho) (fun i => (C.E.levi i).entry) (fun i => stableGeom (C.E.levi i).Y)
      S.individual S.cIE S.computes f S.IE (fun l => S.θE l (S.top f))
      (S.single f) (M.tests.eval p.val) hm

/-- Evaluate the difference formula at the class on the top chart and
transport the theta difference back through the bottom identification. -/
theorem twistedLinks : TwistedLinksStatement := by
  intro src ho he hw hc F _ _ _ _ _ X M t L C N _ _ _ _ D S p f
  have h := (hw hc (S.pair src ho he)).1 p (S.top f)
  change S.IE ⊤ (M.tests.eval p.val) ((D ⊤).orb.ofCompact (S.top f)) -
      S.I ⊤ p ((D ⊤).orb.ofCompact (S.top f)) =
    S.cIE (M.tests.eval p.val) (S.top.symm (S.top f)) - S.cI p ⊤ (S.top f) +
      S.I ⊥ p (S.θ ⊥ ⊤ (S.top f) - S.θE ⊥ (S.top f)) at h
  rw [S.atTopE, S.atTop, S.top.symm_apply_apply] at h
  have bot : S.bottom ((S.ordinaryTheta - S.endoscopicTheta) f) =
      S.θ ⊥ ⊤ (S.top f) - S.θE ⊥ (S.top f) := by
    change S.bottom (S.bottom.symm (S.θ ⊥ ⊤ (S.top f)) -
      S.bottom.symm (S.θE ⊥ (S.top f))) = _
    rw [map_sub, S.bottom.apply_symm_apply, S.bottom.apply_symm_apply]
  rw [← bot, S.atBottom] at h
  exact h

end Langlands.Stabilization.Local.Twisted
