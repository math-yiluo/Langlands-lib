import Langlands.AlgebraicGeometry.NormalizationKernel.Generators

/-! # Every quotient section is displayed by a conductor unit -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.AlgebraicGeometry.NormalizationKernel.Patch
open NormalizationUnits Picard

variable {Y Z : Scheme.{u}} {ξ : Z ⟶ Y} {V W : Y.Opens} {A B : Type u}
  [CommRing A] [CommRing B] {i : A →+* B} {β : Γ(Z, ξ ⁻¹ᵁ V) →+* B}
  {s : Sections ξ} {L M : RigidifiedLineBundle ξ} {d e : Γ(Z, ξ ⁻¹ᵁ V)}
  (P : Patch ξ V i β)
include P

lemma from_line (s : Sections ξ) : ∃ L, Matches (ξ := ξ) L s := by
  choose c hc using (matches_exists (ξ := ξ))
  obtain ⟨L, rfl⟩ := surj P.inj c hc s
  exact ⟨L, hc L⟩

lemma local_pair (hl : Matches L (-s)) (hm : Matches M s)
    (hd : Realizes L V d) (he : Realizes M V e) (hw : W ≤ V) (x : Y) (hx : x ∈ W) :
    ∃ (U : Y.Opens) (hu : U ≤ W), x ∈ U ∧ ∃ (v : Γ(Z, ξ ⁻¹ᵁ U)ˣ) (a b : Γ(Y,U)),
      proj ξ v = res ξ s U ∧ cut (ξ.preimage_mono (hu.trans hw)) d = ξ.app U a * v.val ∧
      cut (ξ.preimage_mono (hu.trans hw)) (d * e) = ξ.app U (a * b) := by
  obtain ⟨D, hxD, u₀, hu₀⟩ := rep_local L x
  obtain ⟨E, hxE, v₀, hv₀⟩ := rep_local M x
  let U := W ⊓ D ⊓ E
  have hw' : U ≤ W := inf_le_left.trans inf_le_left
  have hD : U ≤ D := inf_le_left.trans inf_le_right
  have hE : U ≤ E := inf_le_right
  let u := ur (ξ.preimage_mono hD) u₀
  let v := ur (ξ.preimage_mono hE) v₀
  have hu : Represents L (U := U) u := hu₀.shrink hD
  have hv : Represents M (U := U) v := hv₀.shrink hE
  have h0 : proj ξ (U := U) (u * v) = proj ξ 1 := by
    rw [proj_mul, hl _ _ hu, hm _ _ hv, res_neg, neg_add_cancel, proj_one]
  obtain ⟨r, hr⟩ := lift_ratio ξ P.inj h0
  rw [inv_one, mul_one] at hr
  let h := hw'.trans hw
  obtain ⟨a, ha⟩ := hd.local_mul h hu
  obtain ⟨b, hb⟩ := he.local_mul h hv
  have h' : cut (ξ.preimage_mono h) d = ξ.app U (a * (r⁻¹).val) * v.val := by
    apply u.isUnit.mul_left_cancel
    have hh : ξ.app U (r⁻¹).val * (u.val * v.val) = 1 := by
      change (up ξ (r⁻¹)).val * (u * v).val = 1
      rw [← hr]
      exact congrArg Units.val (show up ξ (r⁻¹) * up ξ r = 1 by rw [map_inv, inv_mul_cancel])
    rw [map_mul, mul_comm u.val, ha]
    linear_combination -ξ.app U a * hh
  refine ⟨U, hw', ⟨⟨hx, hxD⟩, hxE⟩, v, _, b, hm _ _ hv, h', ?_⟩
  rw [map_mul, h', mul_assoc, mul_comm v.val, hb, map_mul _ _ b]

lemma glue_function (h : ∀ x : V, ∃ (U : Y.Opens) (hu : U ≤ V), x.val ∈ U ∧
    ∃ a, cut (ξ.preimage_mono hu) d = ξ.app U a) : ∃ c, d = ξ.app V c := by
  choose U hu hx a ha using h
  have hc : V ≤ iSup U := fun x h => (le_iSup U ⟨x, h⟩) (hx ⟨x, h⟩)
  obtain ⟨c, he, -⟩ := TopCat.Sheaf.existsUnique_gluing' Y.sheaf U V (fun x => homOfLE (hu x))
    hc a (by
      intro x y
      change cut inf_le_left (a x) = cut inf_le_right (a y)
      apply P.inj _
      rw [← cut_app ξ inf_le_left, ← cut_app ξ inf_le_right, ← ha, ← ha, cut_cut, cut_cut])
  refine ⟨c, TopCat.Presheaf.IsSheaf.section_ext Z.sheaf.property ?_⟩
  intro z hz
  let x : V := ⟨ξ z, hz⟩
  refine ⟨ξ ⁻¹ᵁ U x, ξ.preimage_mono (hu x), hx x, ?_⟩
  change cut (ξ.preimage_mono (hu x)) d = cut (ξ.preimage_mono (hu x)) (ξ.app V c)
  have hcx : cut (hu x) c = a x := he x
  rw [ha, cut_app ξ (hu x), hcx]

lemma product_descends (hl : Matches L (-s)) (hm : Matches M s)
    (hd : Realizes L V d) (he : Realizes M V e) : ∃ c, d * e = ξ.app V c := by
  apply P.glue_function
  intro x
  obtain ⟨U, hu, hx, _, a, b, -, -, h⟩ := P.local_pair hl hm hd he le_rfl x.val x.property
  exact ⟨U, hu, hx, a * b, h⟩

lemma product_one (hl : Matches L (-s)) (hm : Matches M s) :
    ∃ d e, Realizes L V d ∧ Realizes M V e ∧ β (d * e) = 1 := by
  obtain ⟨J, hJ, hn⟩ := P.red.auxiliary
  obtain ⟨d, hd, hd'⟩ := P.choose_function L J hJ
  obtain ⟨e, he, he'⟩ := P.choose_function M J hJ
  obtain ⟨c, hc⟩ := P.product_descends hl hm hd he
  obtain ⟨a, ha⟩ := (P.red.detect (d * e)).mpr ⟨c, hc.symm⟩
  have hn' := hn (a - 1) (by
    rw [map_sub, map_one, ha, map_mul]
    convert J.add_mem (J.mul_mem_left (β d) he') hd' using 1
    ring)
  have ha' : IsUnit a := by simpa only [sub_add_cancel] using hn'.isUnit_add_one
  obtain ⟨x, hx⟩ := P.red.onto (i (ha'.unit⁻¹).val)
  obtain ⟨z, hz⟩ := (P.red.detect x).mp ⟨_, hx.symm⟩
  change ξ.app V z = x at hz
  refine ⟨_, _, hd, he.mul z, ?_⟩
  rw [mul_left_comm, map_mul, hz, hx, ← ha, ← map_mul]
  exact (congrArg i (Units.inv_mul ha'.unit)).trans (map_one i)

lemma proj_of_pair (hl : Matches L (-s)) (hm : Matches M s)
    (hd : Realizes L V d) (he : Realizes M V e) {c : Γ(Y,V)} (hc : d * e = ξ.app V c)
    {w : Γ(Z, ξ ⁻¹ᵁ Y.basicOpen c)ˣ} (hw : w.val = cut (ξ.preimage_mono (Y.basicOpen_le c)) d) :
    proj ξ w = res ξ s (Y.basicOpen c) := by
  refine TopCat.Presheaf.IsSheaf.section_ext (Q ξ).property ?_
  intro x hx
  obtain ⟨U, hu, hxU, v, a, b, hv, h, hab⟩ := P.local_pair hl hm hd he (Y.basicOpen_le c) x hx
  let l := hu.trans (Y.basicOpen_le c)
  have heq : cut l c = a * b := by
    apply P.inj _
    rw [← cut_app ξ l, ← hc, hab]
  have ha : IsUnit a := by
    have hh := (P.basic_unit c).map (cut hu)
    rw [cut_cut, heq] at hh
    exact isUnit_of_mul_isUnit_left hh
  have hrep : ur (ξ.preimage_mono hu) w = up ξ ha.unit * v := by
    ext
    change cut (ξ.preimage_mono hu) w.val = ξ.app U a * v.val
    rw [hw, cut_cut, h]
  refine ⟨U, hu, hxU, ?_⟩
  rw [← proj_res ξ hu, hrep, proj_mul, proj_up, zero_add, hv]
  unfold res
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

theorem displays_surjective (s : Sections ξ) : ∃ w, Displays ξ β s w := by
  obtain ⟨L, hl⟩ := P.from_line (-s)
  obtain ⟨M, hm⟩ := P.from_line s
  obtain ⟨d, e, hd, he, h⟩ := P.product_one hl hm
  rw [map_mul] at h
  obtain ⟨c, hc⟩ := P.product_descends hl hm hd he
  obtain ⟨v, hv⟩ := P.lift_unit hc
  exact ⟨⟨β d, β e, h, (mul_comm _ _).trans h⟩, c, d, e, v, rfl, rfl, hc, hv,
    P.proj_of_pair hl hm hd he hc hv⟩

end Langlands.AlgebraicGeometry.NormalizationKernel.Patch
