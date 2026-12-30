import Langlands.Endoscopy.SimultaneousTransfer.ProjectedClass
import Langlands.Endoscopy.SimultaneousTransfer.MatchedClosed
import Langlands.Endoscopy.SimultaneousTransfer.NormDensity

/-! # Cutting stable tests by saturated sets of strong rows -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme
open scoped PointInstances

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000

namespace LocalMatching
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y : StableSpace F}
  (A : LocalMatching X Y)

/-- A set of strong auxiliary rows closed under geometric conjugation
and translation by rational points of the central kernel. -/
def Saturated (U : Set (A.N.rows Y.E)) : Prop :=
  ∀ d b : A.N.rows Y.E, ∀ c : rationalPoints Y.E.C.toGrp,
    geometricConjugate Y.φ (Y.E.includeCenter c * d.val.val) b.val.val → d ∈ U → b ∈ U

variable {A} {U : Set (A.N.rows Y.E)}

theorem Saturated.compl (hu : A.Saturated U) : A.Saturated Uᶜ := by
  intro d b c h hd hb
  apply hd
  exact hu b d c⁻¹ (by simpa only [map_inv, inv_mul_cancel_left] using h.symm.translate Y.E c⁻¹) hb

theorem projectedClass_collision {d b : A.N.rows Y.E} {x : rationalPoints Y.H}
    (hd : x ∈ Y.projectedClass d.val) (hb : x ∈ Y.projectedClass b.val) :
    ∃ c, geometricConjugate Y.φ (Y.E.includeCenter c * d.val.val) b.val.val := by
  obtain ⟨y, hy, rfl⟩ := hd
  obtain ⟨z, hz, he⟩ := hb
  have hk : z * y⁻¹ ∈ Y.E.project.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]
  rw [Y.S.action.kernel] at hk
  obtain ⟨c, hc⟩ := hk
  change geometricConjugate Y.φ d.val.val y at hy
  change geometricConjugate Y.φ b.val.val z at hz
  have h := hy.translate Y.E c
  have eq : Y.E.includeCenter c * y = z := by rw [hc, inv_mul_cancel_right]
  rw [eq] at h
  exact ⟨c, h.trans hz.symm⟩

theorem Saturated.mem_iff (hu : A.Saturated U) (d : A.N.rows Y.E) {x : rationalPoints Y.H}
    (hx : x ∈ Y.projectedClass d.val) :
    (∃ b ∈ U, x ∈ Y.projectedClass b.val) ↔ d ∈ U := by
  constructor
  · rintro ⟨b, hb, h⟩
    obtain ⟨c, hc⟩ := projectedClass_collision (A := A) (d := b) (b := d) h hx
    exact hu b d c hc hb
  exact fun hd => ⟨d, hd, hx⟩

variable [CharZero F]

theorem Saturated.exists_cut (hu : A.Saturated U) (hc : IsClopen U) (g : Y.tests.Test)
    (hg : ∀ y, g.val y ≠ 0 → Y.E.project y ∈ A.N.strongLocus) :
    ∃ b : Y.tests.Test, (∀ y, b.val y ≠ 0 → g.val y ≠ 0) ∧
      (∀ d ∈ U, Y.tests.orbital d.val b = Y.tests.orbital d.val g) ∧
      (∀ d : A.N.rows Y.E, d ∉ U → Y.tests.orbital d.val b = 0) := by
  classical
  let V := {x | ∃ b ∈ U, x ∈ Y.projectedClass b.val}
  let W := {y | g.val y ≠ 0}
  have hw : IsOpen W := g.property.1 {t | t ≠ 0}
  let r : W → A.N.rows Y.E := fun y =>
    ⟨⟨y.val, Y.E.regular_of_strong A.N (hg _ y.property)⟩, hg _ y.property⟩
  have hr : Continuous r := (continuous_subtype_val.subtype_mk _).subtype_mk _
  have hm (y : W) : Y.E.project y.val ∈ V ↔ r y ∈ U :=
    hu.mem_iff (r y) ⟨y.val, ⟨1, TwistedSpace.conj_one _ _⟩, rfl⟩
  have h (y) (hy : g.val y ≠ 0) : ∀ᶠ z in 𝓝 y, Y.E.project z ∈ V ↔ Y.E.project y ∈ V := by
    let a : W := ⟨y, hy⟩
    have he : map Subtype.val (𝓝 a) = 𝓝 y :=
      hw.isOpenMap_subtype_val.map_nhds_eq continuous_subtype_val.continuousAt
    rw [← he, eventually_map]
    by_cases ha : r a ∈ U
    · filter_upwards [hr.continuousAt.preimage_mem_nhds (hc.isOpen.mem_nhds ha)] with z hz
      exact iff_of_true ((hm z).mpr hz) ((hm a).mpr ha)
    filter_upwards [hr.continuousAt.preimage_mem_nhds (hc.compl.isOpen.mem_nhds ha)] with z hz
    exact iff_of_false (mt (hm z).mp hz) (mt (hm a).mp ha)
  have eq (d : A.N.rows Y.E) :=
    StableSpace.orbital_restrictTest (h := h) d.val (d ∈ U) (fun _ hx => hu.mem_iff d hx)
  exact ⟨Y.restrictTest g V h, fun y hy => (StableSpace.mem_of_restrictTest_ne_zero hy).2,
    fun d hd => (eq d).trans (ite_eq_left hd), fun d hd => (eq d).trans (ite_eq_right hd)⟩

end LocalMatching
end Langlands.Endoscopy.SimultaneousTransfer
