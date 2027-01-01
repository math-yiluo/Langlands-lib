import Langlands.Stabilization.Geometric.LocalSupplementaryProjection
import Langlands.Stabilization.Geometric.LocalProjectedSupport

/-! # Compact regular support on the auxiliary group after projection -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Pointwise
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm Local Local.Weighted Ordinary.Local
open Langlands.Global Endoscopy.Global AlgebraicGeometry.PointTopology
open scoped Endoscopy.SimultaneousTransfer.PointInstances
open AuxiliaryHeight HarishChandraSchwartz TraceFormula.Ordinary
attribute [local instance] SourceCentre.testGroup twistedPointTotallyDisconnected
open private geometricMul from Langlands.Endoscopy.SimultaneousTransfer.StableSeparation
open private CentralTranslation.move_over from Langlands.Endoscopy.GeometricTransfer.CentralSupport

variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] {Y : StableSpace k} {X M : SourceSpace k}
  {B R : Type} [AddCommGroup B] [AddCommGroup R]

namespace AuxiliaryHeight

/-- Locus on the auxiliary group over one regular semisimple parameter. -/
def regularFibre (H : AuxiliaryHeight Y B) (p : Regular Y.φ) : Set (rationalPoints Y.J) :=
  {x | H.parameter.point x = H.parameter.index p}

theorem translate_parameter (H : AuxiliaryHeight Y B) (z : centralPoints Y.H)
    {x y : rationalPoints Y.H} (he : H.fibres.Q.value x = H.fibres.Q.value y) :
    H.fibres.Q.value (z.val * x) = H.fibres.Q.value (z.val * y) := by
  let V := {s | TwistedSemisimple Y.θ s ∧ H.fibres.Q.value s = H.fibres.Q.value y}
  have hs := H.fibres.jordan.preimage (O := V) (S := {H.fibres.Q.value y})
    (fun s h => ⟨fun h' => h'.2, fun h' => ⟨h,h'⟩⟩)
  have part (u : rationalPoints Y.H) (hu : H.fibres.Q.value u = H.fibres.Q.value y) :
      ∃ s ∈ V, H.fibres.Q.value (z.val * u) = H.fibres.Q.value (z.val * s) := by
    have h : u ∈ overSemisimple Y.θ V := hs ▸ (show u ∈ H.fibres.Q.value ⁻¹'
      {H.fibres.Q.value y} from hu)
    obtain ⟨_, ⟨s, hv, rfl⟩, ht, w, hw, hw', heq⟩ := CentralTranslation.move_over
      (SimultaneousTransfer.commute_of_mem_center z.property)
      (adjointAt_mul_of_mem_center Y.θ z.property) V (show z.val * u ∈
        CentralTranslation.move z.val (overSemisimple Y.θ V) from ⟨_, h, rfl⟩)
    exact ⟨s,hv,(congrArg H.fibres.Q.value heq.symm).trans (H.fibres.jordan.constant _ ht w hw hw')⟩
  obtain ⟨s, hs, hx⟩ := part x he
  obtain ⟨t, ht, hy⟩ := part y rfl
  have sem (p) (hp : p ∈ V) : TwistedSemisimple Y.θ (z.val * p) := by
    unfold TwistedSemisimple
    rw [adjointAt_mul_of_mem_center Y.θ z.property]
    exact hp.1
  rw [hx,hy]
  exact (H.fibres.classes _ _ (sem s hs) (sem t ht)).mpr (geometricMul z.property
    ((H.fibres.classes _ _ hs.1 ht.1).mp (hs.2.trans ht.2.symm)))

theorem back_fibre (H : AuxiliaryHeight Y B) (Z : FullCentre Y)
    (hz : Z.Z ≤ centralPoints Y.H) (z : Z.lifts) (p : Regular Y.φ)
    {x : rationalPoints Y.J} (hx : x ∈ H.regularFibre (Z.shift z p)) :
    z.val⁻¹ * x ∈ H.regularFibre p := by
  have he := H.translate_parameter (⟨Y.E.project (z.val⁻¹), hz (Z.lifts.inv_mem z.property)⟩)
    (x := Y.E.project x) (y := Y.E.project (z.val * p.val)) hx
  change H.fibres.Q.value (Y.E.project (z.val⁻¹) * Y.E.project x) =
    H.fibres.Q.value (Y.E.project (z.val⁻¹) * Y.E.project (z.val * p.val)) at he
  rw [← map_mul, ← map_mul, inv_mul_cancel_left] at he
  exact he

end AuxiliaryHeight

namespace AuxiliaryProjection

variable [CharZero k] {e : LocalWeightedDatum M (WeilAt k)} {H : AuxiliaryHeight e.Y B}
  {L : SourceLevi X M} {Z : FullCentre e.Y} {G : SourceCentre X}
  {Z₀ J : Type} (T : TranslatedUnipotent X Z₀ J) (P : AuxiliaryProjection L G e H Z)
  {Ω : Set (Regular e.Y.φ)} {D : HeightChart (rationalPoints e.Y.J) R}
  (m : StableCompactModification Ω (G.zeroTests T) H.orbital (fun p => H.eval p.val))

/-- Fixed compact input data for the compactly modified supplementary row. -/
structure CompactRow where
  U : stableGeom e.Y →ₗ[ℂ] Dist X.tests
  shift : ∀ z p, p ∈ Ω → Z.shift z p ∈ Ω
  covariance : P.Covariant Ω U
  support : SupportedOnCompact Z.lifts (fun p : Ω => H.regularFibre p.val)
    fun p x => SupplementaryDatum.regularValue (e := e) H U x p.val
  computes : ∀ f (p : Ω), m.Shat f p =
    SupplementaryDatum.regularAt (e := e) H (P.input T) U f p.val

namespace CompactRow

variable {P T m} (r : P.CompactRow T m)

theorem translates (f : G.zeroTests T) (z : Z.lifts) (p : Ω) :
    m.Shat f ⟨Z.shift z p.val, r.shift z p.val p.property⟩ = (Z.ζ z : ℂ)⁻¹ * m.Shat f p := by
  rw [r.computes, r.computes]
  exact (P.regular_data T r.shift r.covariance f).law z p.val p.property

include r in
theorem bounded {W : Set B} (hZ : Function.Surjective P.lift) (hz : Z.Z ≤ centralPoints e.Y.H)
    (h : H.HeightComparison D) (hc : Z.CompactFibres D) (t : HeightSection H.chart Z.lifts W) :
    FullCentre.BoundedOver m W := by
  intro f
  obtain ⟨K,hK,hf⟩ := (mem_centralCompact.mp f.val.property).2
  let A := twistedHeight X.α
  choose U hu hb using fun y => r.support (G.sliceClass y f.val)
  obtain ⟨V,hv,hV⟩ := Z.compact_parameters h hc t
    (show IsCompact (⋃ y ∈ A.height '' K, U y) from
      (finite_height_image A hK).isCompact_biUnion fun y _ => hu y)
  refine ⟨V,hv,fun p hp hn => hV _ ?_ hp⟩
  let b := H.height (H.parameter.index p.val)
  have hx : G.sliceClass (P.ambient b) f.val ≠ 0 := by
    intro he
    apply hn
    rw [r.computes]
    change r.U ⟨_, eval_mem_stableGeom H.fibres p.val⟩ (G.sliceClass (P.ambient b) f.val) = 0
    rw [he, map_zero]
  obtain ⟨x,hx,hheight⟩ := G.slice_nonzero f.val _ hx
  obtain ⟨u,hu',v,hv',rfl⟩ := hf hx
  obtain ⟨z,he⟩ := hZ (⟨u,hu'⟩ : G.Z)⁻¹
  let q : Ω := ⟨Z.shift z p.val, r.shift z p.val p.property⟩
  have hy : P.ambient (H.height (H.parameter.index q.val)) = A.height v := by
    have hs : H.height (H.parameter.index q.val) = b + H.chart.linear (Additive.ofMul z.val) := by
      change H.height (H.fibres.Q.value (e.Y.E.project (z.val * p.val.val))) =
        H.height (H.fibres.Q.value (e.Y.E.project p.val.val)) + _
      rw [← H.factors, ← H.factors, height_mul_left]
    rw [hs, ambient, P.translate, he]
    change P.ambient b + A.linear (Additive.ofMul u⁻¹) = _
    rw [← hheight, height_mul_left, ofMul_inv, map_neg, add_neg_cancel_right]
  have hd : ¬ Disjoint (H.regularFibre q.val) (saturation Z.lifts (U (A.height v))) := by
    intro hd
    have hq : m.Shat f q = 0 := by
      rw [r.computes]
      change r.U ⟨_, eval_mem_stableGeom H.fibres q.val⟩
        (G.sliceClass (P.ambient (H.height (H.parameter.index q.val))) f.val) = 0
      rw [hy]
      exact hb _ q hd
    have hz' := (r.translates f z p).symm.trans hq
    exact hn ((mul_eq_zero.mp hz').resolve_left (inv_ne_zero (Circle.coe_ne_zero _)))
  obtain ⟨x,hx,w,y,hy',hxy⟩ := Set.not_disjoint_iff.mp hd
  refine ⟨z.val⁻¹ * x, ?_, H.back_fibre Z hz z p.val hx⟩
  refine ⟨_, (z⁻¹ * w).property, y, mem_iUnion₂.mpr ⟨A.height v, ⟨v,hv',rfl⟩, hy'⟩, ?_⟩
  rw [hxy]
  exact mul_smul z⁻¹ w y

end CompactRow
end AuxiliaryProjection
end Langlands.Stabilization.Geometric
