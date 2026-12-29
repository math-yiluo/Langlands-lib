import Langlands.Stabilization.Local.TwistedExterior

/-! # Passing the two compact support bounds to the invariant parameter -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted CompactSystem
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

private theorem saturate_mono {G Y : Type} [Group G] [MulAction G Y] {U V : Set Y}
    (h : U ⊆ V) : saturation G U ⊆ saturation G V := by
  rintro x ⟨g, y, hy, rfl⟩
  exact ⟨g, y, h hy, rfl⟩

theorem twistedExterior : TwistedExteriorStatement := by
  intro laws F _ _ _ _ _ X M t L C N _ _ _ _ D S H Y _ Z _ A B
  have ordinary := laws.support S.sys (Conjugators (rationalTwist M.α))
    (fun p : L.L.regular => {p.val.val}) S.J S.cI S.recursion H.weighted ⊤
  have endoscopic := laws.transfer (fun i => (C.E.levi i).entry)
    (fun i => stableGeom (C.E.levi i).Y) S.individual S.cIE S.computes
    (Conjugators (rationalTwist M.α))
    (fun i => Conjugators (rationalTwist (C.E.levi i).Y.θ))
    (fun i => rationalPoints (C.E.levi i).Y.H)
    (fun p : L.L.regular => M.tests.eval p.val) (fun p => {p.val.val}) H.supp H.rel
    (by
      intro p
      obtain ⟨d, hd, hs⟩ := H.lifts p
      exact ⟨d, hd, fun i y hy => ⟨p.val.val, rfl, hs i y hy⟩⟩)
    H.compact H.individual
  have vanish (f : X.tests.Q) : ∃ Ω : Set (rationalPoints M.G), IsCompact Ω ∧
      ∀ p : L.L.regular, p.val.val ∉ saturation (Conjugators (rationalTwist M.α)) Ω →
        S.cI p ⊤ (S.top f) = 0 ∧ S.cIE (M.tests.eval p.val) f = 0 := by
    obtain ⟨U, hU, hu⟩ := ordinary (S.top f)
    obtain ⟨V, hV, hv⟩ := endoscopic f
    refine ⟨U ∪ V, hU.union hV, fun p hp => ⟨hu p ?_, hv p ?_⟩⟩
    · exact Set.disjoint_singleton_left.mpr fun h => hp (saturate_mono Set.subset_union_left h)
    · exact Set.disjoint_singleton_left.mpr fun h => hp (saturate_mono Set.subset_union_right h)
  refine ⟨vanish, ?_⟩
  intro f _
  obtain ⟨Ω, hΩ, ho⟩ := vanish f
  refine ⟨A.P.value '' Ω, hΩ.image A.P.continuous, ?_⟩
  intro i hi hout
  let p : L.L.regular := ⟨i, hi⟩
  have outside : p.val.val ∉ saturation (Conjugators (rationalTwist M.α)) Ω := by
    rintro ⟨g, y, hy, hg⟩
    apply hout
    refine ⟨y, hy, ?_⟩
    change A.P.value y = A.P.value p.val.val
    rw [hg]
    exact (A.P.invariant (MulOpposite.unop g) y).symm
  obtain ⟨h₁, h₂⟩ := ho p outside
  change regularRow C f p = _
  rw [laws.links laws.src laws.ordinary laws.endoscopic laws.difference laws.quotient S p f,
    h₁, h₂, sub_zero, zero_add]

end Langlands.Stabilization.Local.Twisted
