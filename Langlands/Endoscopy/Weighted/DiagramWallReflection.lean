import Langlands.Endoscopy.Weighted.DiagramHighestLifts
import Langlands.LinearAlgebra.RootDatumEllipticDescent

/-! # Lifting the barred reflection by the orthogonal highest roots -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagramAmbient
open Nonstandard DiagramRootSymmetry Langlands.LinearAlgebra.RootDatumEllipticDescent
open scoped Classical

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} (C : DiagramAmbient P H G)
  (hb : T.θ.indexEquiv '' D.simple = D.simple) [Fintype D.I]

omit [Fintype D.I] in
private theorem orthogonal_product (s : Finset D.I)
    (hs : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → D.datum.pairing j k = 0) :
    ∃ v : D.datum.weylGroup,
      (∀ x, v.val.weightEquiv x = x - ∑ j ∈ s, (D.datum.coroot' j x) • D.datum.root j) ∧
      (∀ y, v.val.coweightEquiv y = y - ∑ j ∈ s, (D.datum.root' j y) • D.datum.coroot j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,fun x => by rw [Finset.sum_empty,sub_zero]; rfl,
      fun y => by rw [Finset.sum_empty,sub_zero]; rfl⟩
  | @insert j s hj ih =>
    obtain ⟨v,hx,hy⟩ := ih (fun k hk l hl => hs k (Finset.mem_insert_of_mem hk) l
      (Finset.mem_insert_of_mem hl))
    have he (k) (hk : k ∈ s) : D.datum.pairing j k = 0 := hs _ (Finset.mem_insert_self _ _) _
      (Finset.mem_insert_of_mem hk) (by rintro rfl; contradiction)
    refine ⟨v * RootPairing.weylGroup.ofIdx D.datum j,?_,?_⟩
    · intro x
      change v.val.weightEquiv (D.datum.reflection j x) = _
      have ha (k) (hk : k ∈ s) : D.datum.coroot' k (D.datum.reflection j x) = D.datum.coroot' k x := by
        rw [D.datum.reflection_apply,map_sub,map_smul,
          show D.datum.coroot' k (D.datum.root j) = 0 from he k hk,smul_zero,sub_zero]
      rw [hx,Finset.sum_insert hj,← sub_sub]
      exact congrArg (_ - ·) (Finset.sum_congr rfl fun k hk => by rw [ha k hk])
    · intro y
      change D.datum.coreflection j (v.val.coweightEquiv y) = _
      have ha : D.datum.root' j (v.val.coweightEquiv y) = D.datum.root' j y := by
        rw [hy,map_sub,map_sum,Finset.sum_eq_zero,sub_zero]
        intro k hk
        rw [map_smul,show D.datum.root' j (D.datum.coroot k) = 0 from he k hk,smul_zero]
      rw [D.datum.coreflection_apply,ha,hy,Finset.sum_insert hj]
      abel

include hb in
theorem highest_product (r : Roots C) : ∃ v : D.datum.weylGroup,
    (∀ x, v.val.weightEquiv x = x - ∑ j ∈ C.highestLifts r, (D.datum.coroot' j x) • D.datum.root j) ∧
    (∀ y, v.val.coweightEquiv y = y - ∑ j ∈ C.highestLifts r, (D.datum.root' j y) • D.datum.coroot j) :=
  orthogonal_product _ fun _ hj _ hk => C.highest_orthogonal hb hj hk

/-- Absolute Weyl element reflecting the orthogonal highest roots. -/
def wallReflection (hb : T.θ.indexEquiv '' D.simple = D.simple) (r : Roots C) :=
  (C.highest_product hb r).choose

theorem wall_weight (r : Roots C) (x : D.X) : (C.wallReflection hb r).val.weightEquiv x =
    x - ∑ j ∈ C.highestLifts r, (D.datum.coroot' j x) • D.datum.root j :=
  (C.highest_product hb r).choose_spec.1 x

theorem wall_coweight (r : Roots C) (y : D.Y) : (C.wallReflection hb r).val.coweightEquiv y =
    y - ∑ j ∈ C.highestLifts r, (D.datum.root' j y) • D.datum.coroot j :=
  (C.highest_product hb r).choose_spec.2 y

theorem wall_root {r : Roots C} {j : D.I} (hj : j ∈ C.highestLifts r) :
    (C.wallReflection hb r).val.weightEquiv (D.datum.root j) = -D.datum.root j := by
  rw [C.wall_weight,Finset.sum_eq_single_of_mem j hj]
  · rw [show D.datum.coroot' j (D.datum.root j) = 2 from D.datum.pairing_same j,two_smul]
    abel
  · intro k hk hn
    rw [show D.datum.coroot' k (D.datum.root j) = 0 from C.highest_orthogonal hb hj hk hn.symm,
      zero_smul]

theorem wall_coroot {r : Roots C} {j : D.I} (hj : j ∈ C.highestLifts r) :
    (C.wallReflection hb r).val.coweightEquiv (D.datum.coroot j) = -D.datum.coroot j := by
  rw [C.wall_coweight,Finset.sum_eq_single_of_mem j hj]
  · rw [show D.datum.root' j (D.datum.coroot j) = 2 from D.datum.pairing_same j,two_smul]
    abel
  · intro k hk hn
    rw [show D.datum.root' k (D.datum.coroot j) = 0 from C.highest_orthogonal hb hk hj hn,zero_smul]

theorem wall_restrict (r : Roots C) (y : G.Y) :
    (C.wallReflection hb r).val.coweightEquiv (C.g y) =
      C.g y - (if C.multiple r then 2 * r.val y else r.val y) • (C.corootNorm r).val := by
  rw [C.wall_coweight,(C.highest_norms hb r).2,Submodule.coe_sum,Finset.smul_sum]
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun j hj => ?_)
  have he : D.datum.root' j (C.g y) = if C.multiple r then 2 * r.val y else r.val y := by
    change diagramRestriction C j y = _
    unfold highestLifts at hj
    split
    · next hm => rw [ite_eq_left hm] at hj; exact C.mem_doubles.mp hj y
    · next hm => rw [ite_eq_right hm] at hj; rw [C.mem_lifts.mp hj]
  rw [he]
  rfl

variable {K : Type} [Field K] {ε : D'.X →+ Additive Kˣ} (hc : HasDiagramCentralizerRoots C ε)
  (F : DiagramFolding C)

include hc F in
theorem wall_barred {j : G.I} {r : Roots C} (hj : C.centralizerIndex hb hc j = r) (y : G.Y) :
    (C.wallReflection hb r).val.coweightEquiv (C.g y) = C.g (G.datum.coreflection j y) := by
  have ho := C.orbitAt_val hb r
  rw [C.wall_restrict,G.datum.coreflection_apply,map_sub,map_smul,(C.norm_pair hb r).1]
  rcases (C.centralizerIndex_eq hb hc).mp hj with h|h
  · have he := F.single (C.orbitAt hb r) j (fun z => by rw [ho,h])
    rw [he,← C.multiple_iff ho,h]
    by_cases hm : C.multiple r
    · rw [ite_eq_left hm,ite_eq_left hm,two_smul,smul_add,two_mul,add_smul]
    · rw [ite_eq_right hm,ite_eq_right hm,one_smul]
  · have he := F.double (C.orbitAt hb r) j (fun z => by rw [ho,h])
    obtain ⟨k,_,hk⟩ := C.centralizer_lift hc j
    have hm : C.multiple r := ⟨k,by rw [hk]; exact h⟩
    rw [ite_eq_left hm,he,h]

variable {Λ : Type} [Group Λ] {a : DiagramRootSymmetry C Λ} {g : Λ} {i : a.Pos}
  (w : a.AdjacentChamber g i)

omit [Fintype D.I] in
include hb in
theorem weyl_unique {u v : D.datum.weylGroup}
    (he : ∀ j, diagramRestriction C (u.val.indexEquiv j) w.y =
      diagramRestriction C (v.val.indexEquiv j) w.y) : u = v := by
  obtain ⟨b,hb'⟩ := w.absolute_base hb
  let t := u * v⁻¹
  have hp (j) : b.IsPos (t.val.indexEquiv j) ↔ b.IsPos j := by
    rw [hb',hb']
    change 0 < diagramRestriction C (u.val.indexEquiv (v.val.indexEquiv.symm j)) w.y ↔ _
    rw [he,Equiv.apply_symm_apply]
  apply mul_inv_eq_one.mp
  apply weyl_eq_one_of_mem_based b t
  intro j
  exact (b.mem_support_equiv_iff_of_isPos D.datum t.val.indexEquiv t.val.weightEquiv
    (fun k => (t.val.toHom.root_weightMap_apply _ _ k).symm) hp j).symm

include hc F in
theorem wall_unique {j : G.I} (hj : C.centralizerIndex hb hc j = i.val)
    (v : D.datum.weylGroup) (hv : ∀ k, diagramRestriction C (v.val.indexEquiv k) w.y =
      diagramRestriction C k (G.datum.coreflection j w.y)) : v = C.wallReflection hb i.val := by
  refine C.weyl_unique hb w fun k => ?_
  rw [hv]
  let u := C.wallReflection hb i.val
  change _ = D.datum.toLinearMap (D.datum.root (u.val.indexEquiv k)) (C.g w.y)
  rw [← show u.val.weightEquiv (D.datum.root k) = D.datum.root (u.val.indexEquiv k) from
    u.val.toHom.root_weightMap_apply _ _ k,u.val.toLinearMap_weightEquiv]
  rw [show u.val.coweightEquiv (C.g w.y) = _ from C.wall_barred hb hc F hj w.y]
  rfl

end Langlands.Endoscopy.Weighted.DiagramAmbient
