import Langlands.Endoscopy.SimultaneousTransfer.NormLift
import Langlands.Endoscopy.SimultaneousTransfer.StableIntegrand

/-! # A distinguished rational match on a neighborhood in the target slice -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme
open scoped PointInstances
open private RegularSlice.project_mem from Langlands.Endoscopy.SimultaneousTransfer.StableIntegrand
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {X : SourceSpace F} {Y : StableSpace F} {A : LocalMatching X Y}
  {δ : Regular Y.φ} {p : Regular X.α}

namespace LocalMatching.NormLift
variable (L : A.NormLift δ p)

/-- The strong rows whose projected difference belongs to the target of the local norm. -/
def domain : Set (A.N.rows Y.E) :=
  {d | ∃ v ∈ L.e.target, v.val = Y.E.project d.val.val * (Y.E.project δ.val)⁻¹}

omit [CharZero F] in
theorem nearby : ∀ᶠ q in 𝓝 δ.val, ∀ d : A.N.rows Y.E, d.val.val = q →
    RegularSlice.Same δ d.val → d ∈ L.domain := by
  obtain ⟨U, hu, he⟩ := isOpen_induced_iff.mp L.e.open_target
  have h1 : (1 : rationalPoints Y.H) ∈ U := by
    have h := L.mem
    rw [← he] at h
    exact h
  have hc : Continuous (fun z => Y.E.project z * (Y.E.project δ.val)⁻¹) :=
    Y.E.continuous_project.mul continuous_const
  have hδ := hc.tendsto δ.val
  rw [mul_inv_cancel] at hδ
  filter_upwards [hδ (hu.mem_nhds h1)] with q hq
  rintro d rfl hd
  have hm := RegularSlice.project_mem (Y.S.projection δ) _ hd
  rw [map_mul, map_inv] at hm
  refine ⟨⟨_, hm⟩, ?_, rfl⟩
  rw [← he]
  exact hq

open Classical in
private def coordinate (d : A.N.rows Y.E) : neutralPoints (Y.S.projection δ).i :=
  if h : d ∈ L.domain then Classical.choose h else 1

omit [CharZero F] in
private theorem coordinate_spec (d : A.N.rows Y.E) (hd : d ∈ L.domain) :
    L.coordinate d ∈ L.e.target ∧
    (L.coordinate d).val = Y.E.project d.val.val * (Y.E.project δ.val)⁻¹ := by
  rw [coordinate, dite_eq_left hd]
  exact Classical.choose_spec hd

omit [CharZero F] in
private theorem diagrams {d b : A.N.rows Y.E} (hd : d ∈ L.domain) (hb : b ∈ L.domain) :
    A.N.SameConjugators (Y.E.project d.val.val) (Y.E.project b.val.val)
      ((L.e.symm (L.coordinate d)).val * p.val) ((L.e.symm (L.coordinate b)).val * p.val) := by
  obtain ⟨h, h'⟩ := L.coordinate_spec d hd
  obtain ⟨k, k'⟩ := L.coordinate_spec b hb
  have ht := L.translate _ h _ k
  rwa [h', k', inv_mul_cancel_right, inv_mul_cancel_right] at ht

/-- The distinguished section, extended off the domain by its original regular point. -/
def sectionPoint (d : A.N.rows Y.E) : Regular X.α := by
  refine ⟨(L.e.symm (L.coordinate d)).val * p.val, ?_⟩
  by_cases hd : d ∈ L.domain
  · apply NormData.model_of_strong_related d.property
    obtain ⟨x, y, t, _, hx, hy, _⟩ := L.diagrams hd hd
    exact ⟨t, x, y, hx, hy⟩
  · rw [coordinate, dite_eq_right hd, L.inverse_one, OneMemClass.coe_one, one_mul]
    exact p.property

theorem center (d : A.N.rows Y.E) (hd : d.val = δ) : d ∈ L.domain ∧ L.sectionPoint d = p := by
  have h : d ∈ L.domain := ⟨1, L.mem, by rw [hd, mul_inv_cancel, OneMemClass.coe_one]⟩
  have he : L.coordinate d = 1 := by
    apply Subtype.ext
    rw [(L.coordinate_spec d h).2, hd, mul_inv_cancel, OneMemClass.coe_one]
  refine ⟨h, Subtype.ext ?_⟩
  change (L.e.symm (L.coordinate d)).val * p.val = p.val
  rw [he, L.inverse_one, OneMemClass.coe_one, one_mul]

theorem common_rows {d b : A.N.rows Y.E} (hd : d ∈ L.domain) (hb : b ∈ L.domain) :
    A.N.SameConjugators (Y.E.project d.val.val) (Y.E.project b.val.val)
      (L.sectionPoint d).val (L.sectionPoint b).val :=
  L.diagrams hd hb

theorem mem_locus {d : A.N.rows Y.E} (hd : d ∈ L.domain) :
    (L.sectionPoint d).val ∈ A.N.locus Y.E d.val := by
  obtain ⟨x, y, t, _, hx, hy, _⟩ := L.common_rows hd hd
  exact ⟨d.property, (L.sectionPoint d).property, t, x, y, hx, hy⟩

theorem enumeration {T : Type v} (d : T → A.N.rows Y.E) (hd : ∀ t, d t ∈ L.domain)
    (a : T) : Nonempty (A.NormEnumeration a d L.sectionPoint) :=
  NormEnumeration.nonempty A a d L.sectionPoint fun t => L.common_rows (hd a) (hd t)

theorem same_rows (d b : A.N.rows Y.E) :
    RegularSlice.Same (L.sectionPoint d) (L.sectionPoint b) := by
  have h (c : A.N.rows Y.E) : RegularSlice.Same p (L.sectionPoint c) := by
    change (L.e.symm (L.coordinate c)).val * p.val * p.val⁻¹ ∈
      (rationalTwist X.α).centralizer p.val
    rw [mul_inv_cancel_right]
    exact X.D.le p (L.e.symm (L.coordinate c)).property
  unfold RegularSlice.Same
  rw [← (h d).rational]
  let H := (rationalTwist X.α).centralizer p.val
  have hm := H.mul_mem (h b) (H.inv_mem (h d))
  rwa [mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel_right] at hm

theorem continuous_section {T : Type v} [TopologicalSpace T] (d : T → A.N.rows Y.E)
    (hd : ∀ t, d t ∈ L.domain) (hc : Continuous (fun t => (d t).val)) :
    Continuous (fun t => (L.sectionPoint (d t)).val) := by
  have h : Continuous (fun t => L.coordinate (d t)) := by
    rw [continuous_induced_rng]
    apply ((Y.E.continuous_project.comp (continuous_subtype_val.comp hc)).mul
      (continuous_const (y := (Y.E.project δ.val)⁻¹))).congr
    exact fun t => (L.coordinate_spec _ (hd t)).2.symm
  have hk : Continuous (fun t => L.e.symm (L.coordinate (d t))) :=
    L.e.continuousOn_symm.comp_continuous h (fun t => (L.coordinate_spec _ (hd t)).1)
  exact (continuous_subtype_val.comp hk).mul continuous_const

end LocalMatching.NormLift
end Langlands.Endoscopy.SimultaneousTransfer
