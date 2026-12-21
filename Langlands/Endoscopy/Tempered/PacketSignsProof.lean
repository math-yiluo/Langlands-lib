import Langlands.Endoscopy.Tempered.PacketSignsStatement
import Langlands.Endoscopy.Packet.CollapseProof

/-! # Comparison of determinant coordinates with packet classes -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization Packet

universe i s u
variable {I : Type i} [Fintype I] {B : Signs I}
  {ι : Type u} [Fintype ι] {F : GoodFamily ι}

private theorem collapseOnto (F : GoodFamily ι) : Function.Surjective F.collapse := by
  obtain ⟨E, h, -⟩ := (Packet.collapse F).2.2
  intro v
  obtain ⟨x, hx⟩ := F.relations.mkQ_surjective (E.symm v)
  exact ⟨x, by rw [← h, hx, E.apply_symm_apply]⟩

private theorem quotientByParity (F : GoodFamily ι) :
    ∃ q : A F.Class →ₗ[Bit] F.Full,
      (∀ x, q (F.collapse x) = F.centralRelations.mkQ x) ∧
      ∀ v, q v = 0 ↔ ∃ b : Bit, v = b • F.classParity := by
  have hk := (Packet.collapse F).2.1
  have hle : LinearMap.ker F.collapse ≤ LinearMap.ker F.centralRelations.mkQ := by
    rw [hk, Submodule.ker_mkQ]
    exact le_sup_left
  let q := F.collapse.liftOfSurjective (collapseOnto F) ⟨F.centralRelations.mkQ, hle⟩
  have hq (x) : q (F.collapse x) = F.centralRelations.mkQ x :=
    LinearMap.equivOfSurjective_apply (collapseOnto F) hle
  refine ⟨q, hq, fun v => ?_⟩
  obtain ⟨x, rfl⟩ := collapseOnto F v
  rw [hq, ← LinearMap.mem_ker, Submodule.ker_mkQ, GoodFamily.centralRelations,
    Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, w, hw, rfl⟩
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [← hk, LinearMap.mem_ker] at hy
    exact ⟨b, by rw [map_add, hy, zero_add, map_smul, F.collapse_z]⟩
  · rintro ⟨b, hb⟩
    refine ⟨x - b • z ι, ?_, b • z ι, Submodule.mem_span_singleton.mpr ⟨b, rfl⟩,
      sub_add_cancel _ _⟩
    rw [← hk, LinearMap.mem_ker, map_sub, map_smul, F.collapse_z, hb, sub_self]

namespace WeakGlobalization.Signs.Classes
variable (C : B.Classes F)

private def restrictRaw : B.raw →ₗ[Bit] A F.Class where
  toFun a c := a.val (C.tag c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem scalar_iff (a : B.raw) (b : Bit) :
    (∀ j, a.val j = b * B.z j) ↔ C.restrictRaw a = b • F.classParity := by
  have hz (c) : B.z (C.tag c) = F.classParity c := by
    rw [Signs.z, ite_eq_left ((C.active _).mpr ⟨c, rfl⟩), C.mult]
    rfl
  constructor
  · intro h
    funext c
    change a.val (C.tag c) = b * F.classParity c
    rw [h, hz]
  · intro h j
    by_cases hj : B.Active j
    · obtain ⟨c, rfl⟩ := (C.active j).mp hj
      rw [hz]
      exact congrFun h c
    · rw [a.property.1 j hj, Signs.z, ite_eq_right hj, mul_zero]

private theorem restrict_det (a : B.raw) :
    F.classDet (C.restrictRaw a) = dimParity B.dim a.val := by
  change ∑ c, a.val (C.tag c) * (F.classDim c : Bit) = ∑ j, a.val j * (B.dim j : Bit)
  have h := Finset.sum_subset (f := fun j => a.val j * (B.dim j : Bit))
    (Finset.subset_univ (Finset.univ.map C.tag)) (by
      intro j _ hj
      have hj' : ¬B.Active j := by
        intro ha
        obtain ⟨c, rfl⟩ := (C.active j).mp ha
        exact hj (Finset.mem_map.mpr ⟨c, Finset.mem_univ _, rfl⟩)
      rw [a.property.1 j hj', zero_mul])
  rw [← h, Finset.sum_map]
  simp_rw [C.dim]

end WeakGlobalization.Signs.Classes

theorem packetSigns : PacketSignsStatement.{i,s,u} := by
  intro I _ B Q ι _ F C
  obtain ⟨q, hq, hz⟩ := quotientByParity F
  let p := q.comp C.restrictRaw
  have hk : LinearMap.ker Q.project = LinearMap.ker p := by
    ext a
    rw [LinearMap.mem_ker, LinearMap.mem_ker, Q.zero]
    change _ ↔ q (C.restrictRaw a) = 0
    rw [hz]
    exact exists_congr (C.scalar_iff a)
  let mark := Q.project.liftOfSurjective Q.onto ⟨p, hk.le⟩
  have hm (a) : mark (Q.project a) = p a := LinearMap.equivOfSurjective_apply Q.onto hk.le
  refine ⟨mark, ?_, fun a => ?_⟩
  · intro v w hvw
    obtain ⟨a, rfl⟩ := Q.onto v
    obtain ⟨b, rfl⟩ := Q.onto w
    rw [hm, hm] at hvw
    apply sub_eq_zero.mp
    rw [← map_sub, ← LinearMap.mem_ker, hk, LinearMap.mem_ker, map_sub, hvw, sub_self]
  · obtain ⟨x, hx⟩ := collapseOnto F (C.restrictRaw a)
    refine ⟨⟨x, congrFun hx⟩, fun y hy => ?_⟩
    have he : F.collapse y = C.restrictRaw a := funext hy
    constructor
    · rw [hm, ← hq, he]
      rfl
    · intro h
      change F.det y = 0
      rw [← F.classDet_collapse, he, C.restrict_det]
      exact a.property.2 h

end Langlands.Endoscopy.Tempered
