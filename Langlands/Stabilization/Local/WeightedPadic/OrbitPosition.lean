import Langlands.Stabilization.Local.WeightedPadic.OrbitCuts
import Langlands.Representation.Geometric.RepresentedGeometricLemmaGeometryProof
import Langlands.Representation.Geometric.RepresentedGeometricLemmaStabilizerGeometry
import Langlands.Representation.Geometric.RepresentedGeometricLemmaTargetEndpoint

/-! # Twisting and the projected stabilizer at a good representative -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1400000

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open Aubert.General Aubert.General.RepresentedParabolic
open scoped Endoscopy.SimultaneousTransfer.PointInstances InducedSections
attribute [local instance] Weighted.twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {M L N H : SourceSpace F}
    (C : SourceLevi M L) (D : SourceLevi M N) (x z : rationalPoints M.G)

local notation "G₀" => rationalPoints M.G
local notation "L₀" => rationalPoints L.G
local notation "α₀" => rationalPoints.mapEquiv M.α
local notation "β₀" => rationalPoints.mapEquiv L.α

abbrev Intersection := GeometricLemmaIntersectionDatum D.L.incl D.L.levi D.L.radical
  D.L.parabolic D.L.unipotent D.L.rational D.L.decomposition C.L.incl C.L.levi C.L.radical
  C.L.parabolic C.L.unipotent C.L.rational C.L.decomposition z

/-- Ordinary double coset geometry with the parabolics in the order used by `project`. -/
theorem exists_intersection : ∃ y, project C D y = project C D x ∧ Nonempty (Intersection C D y) := by
  obtain ⟨n, f, r, hr, ⟨h⟩⟩ := representedGeometricLemmaGeometry F M.G M.D.reductive
    _ _ _ _ _ _ D.L.incl D.L.levi D.L.radical D.L.parabolic D.L.rational D.L.unipotent
    D.L.decomposition C.L.incl C.L.levi C.L.radical C.L.parabolic C.L.rational C.L.unipotent
    C.L.decomposition
  obtain ⟨i, hi⟩ := f.surjective (project C D x)
  exact ⟨r i, (hr i).trans hi, ⟨h i⟩⟩

theorem projected_stabilizer (I : Intersection C D z) :
    (stabilizer C D z).map (base C) = pointImage I.q' := by
  let R := I.dynamicRealizationOfParabolicDynamic parabolicDynamic M.D.reductive
  let e := InducedSections.leviEquiv C
  let f := (InducedSections.decomp C).projection
  have he (l : L₀) : l ∈ pointImage I.q' ↔ e l ∈ (stabilizer C D z).map f := by
    rw [show (stabilizer C D z).map f = _ from R.map_stabilizer_eq_targetParabolic]
    exact I.mem_targetParabolicPoints_leviPointsEquiv l
  ext l
  rw [he]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, (e.apply_symm_apply (f p)).symm⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨p, hp, (congrArg e.symm h).trans (e.symm_apply_apply l)⟩

theorem stab_iff (p : parabolic C) :
    p ∈ stabilizer C D z ↔ z * p.val * z⁻¹ ∈ parabolic D := by
  change MulAut.conj (z⁻¹)⁻¹ p.val ∈ parabolic D ↔ _
  rw [inv_inv, MulAut.conj_apply]

private theorem ad_mem (g : G₀) : originAction C g ∈ parabolic C ↔ g ∈ parabolic C := by
  constructor
  · intro h
    simpa only [ContinuousMulEquiv.symm_apply_apply] using originAction_symm_mem C h
  · intro h
    obtain ⟨q, he, -⟩ := originAction_parabolic C ⟨_, h⟩
    exact he ▸ q.property

theorem originAction_eq (g : G₀) : originAction C g = C.L.z * α₀ g * C.L.z⁻¹ :=
  eq_mul_inv_of_mul_eq (originAction_mul C g)

/-- Representatives of the same double coset have the same image under the twist. -/
private theorem fixed_change (h : project C D x = project C D z) :
    project C D (D.L.z * α₀ x * C.L.z⁻¹) = project C D (D.L.z * α₀ z * C.L.z⁻¹) := by
  obtain ⟨d, hd, b, hb, rfl⟩ := DoubleCoset.eq.mp h
  refine DoubleCoset.eq.mpr ⟨originAction D d, (ad_mem D d).mpr hd,
    originAction C b, (ad_mem C b).mpr hb, ?_⟩
  rw [originAction_eq, originAction_eq, map_mul, map_mul]
  group

/-- A fixed class gives an equality with a translator on each side. -/
theorem fixed_translators (h : Fixed C D (project C D z)) :
    ∃ (w : parabolic C) (d : parabolic D), z * w.val * C.L.z = d.val * D.L.z * α₀ z := by
  obtain ⟨y, hy, ht⟩ := h
  obtain ⟨a, ha, b, hb, he⟩ := DoubleCoset.eq.mp (ht.symm.trans (fixed_change C D y z hy))
  refine ⟨⟨b, hb⟩, ⟨a⁻¹, (parabolic D).inv_mem ha⟩, ?_⟩
  change z * b * C.L.z = a⁻¹ * D.L.z * α₀ z
  calc
    _ = a⁻¹ * (a * z * b) * C.L.z := by group
    _ = _ := by rw [← he]; group

section Translation
variable (w : parabolic C) (d : parabolic D)
  (h : z * w.val * C.L.z = d.val * D.L.z * rationalPoints.mapEquiv M.α z)

include h in
private theorem translate_stab (a b : parabolic C)
    (he : b.val = w.val * originAction C a.val * w.val⁻¹) :
    b ∈ stabilizer C D z ↔ a ∈ stabilizer C D z := by
  have eq : z * b.val * z⁻¹ = d.val * originAction D (z * a.val * z⁻¹) * d.val⁻¹ := by
    rw [he, originAction_eq, originAction_eq, map_mul, map_mul, map_inv]
    calc
      _ = z * w.val * C.L.z * α₀ a.val * (z * w.val * C.L.z)⁻¹ := by group
      _ = _ := by rw [h]; group
  rw [stab_iff, stab_iff, eq, Subgroup.mul_mem_cancel_right _ ((parabolic D).inv_mem d.property),
    Subgroup.mul_mem_cancel_left _ d.property, ad_mem]

include h in
/-- The action of the projected translator and the Levi automorphism stabilizes
exactly the projected parabolic. -/
theorem normalized (I : Intersection C D z) (m : L₀) :
    base C w * β₀ m * (base C w)⁻¹ ∈ pointImage I.q' ↔ m ∈ pointImage I.q' := by
  rw [← projected_stabilizer C D z I]
  constructor
  · rintro ⟨b, hb, he⟩
    obtain ⟨a, ha, hc⟩ := originAction_preimage C (w⁻¹ * b * w)
    have h0 : b.val = w.val * originAction C a.val * w.val⁻¹ := by
      rw [← ha, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
      group
    refine ⟨a, (translate_stab C D z w d h a b h0).mp hb, ?_⟩
    apply (rationalPoints.mapEquiv L.α).injective
    rw [← hc, map_mul, map_mul, map_inv, he]
    group
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hc⟩ := originAction_parabolic C a
    refine ⟨w * b * w⁻¹, (translate_stab C D z w d h a _ ?_).mpr ha, ?_⟩
    · rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hb]
    · rw [map_mul, map_mul, map_inv, hc]

include h in
/-- Changing the twisted origin by the projected parabolic is absorbed by
the stabilizer. The resulting base data work at the original representative. -/
theorem orbit_base (I : Intersection C D z) (hx : project C D z = project C D x)
    (Q : SourceLevi L H) (hQ : parabolic Q = pointImage I.q')
    (hz : Q.L.z * (base C w)⁻¹ ∈ pointImage I.q') : Nonempty (OrbitBase C D x Q) := by
  obtain ⟨a, ha, b, hb, hz'⟩ := DoubleCoset.eq.mp hx.symm
  let b' : parabolic C := ⟨b, hb⟩
  rw [← projected_stabilizer C D z I] at hz hQ
  obtain ⟨p, hp, he⟩ := hz
  let r : parabolic D := ⟨_, (stab_iff C D z p).mp hp⟩
  let a' : parabolic D := ⟨_, (ad_mem D a).mpr ha⟩
  refine ⟨⟨b', ?_, p * w, ?_, (⟨a, ha⟩ : parabolic D)⁻¹ * r * d * a', ?_⟩⟩
  · intro k
    rw [hQ]
    refine ⟨_, (stab_iff C D z _).mpr ?_, rfl⟩
    have hk := (stab_iff C D x k.val).mp k.property
    rw [hz', Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
    change a * x * b * (b⁻¹ * k.val.val * b) * (a * x * b)⁻¹ ∈ parabolic D
    convert (parabolic D).mul_mem ((parabolic D).mul_mem ha hk) ((parabolic D).inv_mem ha) using 1
    group
  · rw [map_mul, he, inv_mul_cancel_right]
  · have heq : x * b = a⁻¹ * z := by rw [hz']; group
    change x * b * (p.val * w.val) * C.L.z =
      a⁻¹ * (z * p.val * z⁻¹) * d.val * originAction D a * D.L.z * α₀ (x * b)
    rw [heq, originAction_eq, map_mul, map_inv]
    calc
      _ = a⁻¹ * (z * p.val * z⁻¹) * (z * w.val * C.L.z) := by group
      _ = _ := by rw [h]; group

end Translation
end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells
