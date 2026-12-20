import Langlands.AlgebraicGeometry.NormalizationKernel.Patch
import Langlands.AlgebraicGeometry.NormalizationUnitsProof

/-! # Units on the conductor as sections of the quotient sheaf -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.AlgebraicGeometry.NormalizationKernel
open NormalizationUnits

variable {Y Z : Scheme.{u}} {ξ : Z ⟶ Y} {U V W : Y.Opens} {A B : Type u}
  [CommRing A] [CommRing B] {i : A →+* B} {β : Γ(Z, ξ ⁻¹ᵁ V) →+* B}
  {s t : Sections ξ} {w w' : Bˣ}

/-- A unit on the upper conductor algebra and a section represented by the same function
on a principal open containing the conductor. The second function lifts the inverse. -/
def Displays (ξ : Z ⟶ Y) {V : Y.Opens} (β : Γ(Z, ξ ⁻¹ᵁ V) →+* B) (s : Sections ξ) (w : Bˣ) : Prop :=
  ∃ (c : Γ(Y,V)) (d e : Γ(Z, ξ ⁻¹ᵁ V)) (v : Γ(Z, ξ ⁻¹ᵁ Y.basicOpen c)ˣ),
    β d = w.val ∧ β e = (w⁻¹).val ∧ d * e = ξ.app V c ∧
    v.val = cut (ξ.preimage_mono (Y.basicOpen_le c)) d ∧ proj ξ v = res ξ s (Y.basicOpen c)

lemma proj_one (ξ : Z ⟶ Y) (U : Y.Opens) : proj ξ (U := U) 1 = 0 :=
  map_zero (CategoryTheory.Limits.cokernel.π (NormalizationUnits.inclusion ξ) |>.hom.app (op U)).hom

lemma proj_zero_of_iso (h : W ≤ U) (hi : IsIso (ξ ∣_ U)) (v : Γ(Z, ξ ⁻¹ᵁ W)ˣ) :
    proj ξ (U := W) v = 0 := by
  have := app_iso_of_le ξ h hi
  let a := Units.map (inv (ξ.app W)).hom.toMonoidHom v
  have ha : up ξ a = v := by
    ext
    exact ConcreteCategory.congr_hom (IsIso.inv_hom_id (ξ.app W)) v.val
  exact (congrArg (proj ξ (U := W)) ha.symm).trans (proj_up ξ a)

lemma res_add (ξ : Z ⟶ Y) (s t : Sections ξ) (U : Y.Opens) :
    res ξ (s + t) U = res ξ s U + res ξ t U :=
  map_add ((Q ξ).obj.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom _ _

lemma res_zero (ξ : Z ⟶ Y) (U : Y.Opens) : res ξ 0 U = 0 :=
  map_zero ((Q ξ).obj.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom

lemma res_neg (ξ : Z ⟶ Y) (s : Sections ξ) (U : Y.Opens) : res ξ (-s) U = -res ξ s U :=
  map_neg ((Q ξ).obj.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom _

lemma Displays.add (h : Displays ξ β s w) (h' : Displays ξ β t w') :
    Displays ξ β (s + t) (w * w') := by
  obtain ⟨c, d, e, v, hd, he, hc, hv, hp⟩ := h
  obtain ⟨c', d', e', v', hd', he', hc', hv', hp'⟩ := h'
  have hl : Y.basicOpen (c * c') ≤ Y.basicOpen c := by rw [Scheme.basicOpen_mul]; exact inf_le_left
  have hr : Y.basicOpen (c * c') ≤ Y.basicOpen c' := by rw [Scheme.basicOpen_mul]; exact inf_le_right
  refine ⟨c * c', d * d', e * e', ur (ξ.preimage_mono hl) v * ur (ξ.preimage_mono hr) v',
    by rw [map_mul, hd, hd']; rfl, by rw [map_mul, he, he', mul_inv]; rfl, ?_, ?_, ?_⟩
  · rw [map_mul, ← hc, ← hc']; ring
  · change cut _ v.val * cut _ v'.val = _
    rw [hv, hv', cut_cut, cut_cut, map_mul]
  · rw [proj_mul, proj_shrink ξ hl hp, proj_shrink ξ hr hp', res_add]

namespace Patch
variable (P : Patch ξ V i β)
include P

lemma lift_unit {c : Γ(Y,V)} {d e : Γ(Z, ξ ⁻¹ᵁ V)} (h : d * e = ξ.app V c) :
    ∃ v : Γ(Z, ξ ⁻¹ᵁ Y.basicOpen c)ˣ, v.val = cut (ξ.preimage_mono (Y.basicOpen_le c)) d := by
  change IsUnit (cut (ξ.preimage_mono (Y.basicOpen_le c)) d)
  have hu := (P.basic_unit c).map (ξ.app (Y.basicOpen c)).hom
  change IsUnit (ξ.app _ _) at hu
  rw [← cut_app ξ (Y.basicOpen_le c), ← h, map_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

lemma complementary {c : Γ(Y,V)} (hc : β (ξ.app V c) = 1) (x : Y) (hx : x ∉ Y.basicOpen c) :
    ∃ U : Y.Opens, x ∈ U ∧ IsIso (ξ ∣_ U) := by
  by_cases hxV : x ∈ V
  · refine ⟨Y.basicOpen (1 - c), ?_, P.iso_of_zero _ (by simp [hc])⟩
    have hh := Y.basicOpen_add_le c (1 - c)
    rw [add_sub_cancel, Scheme.basicOpen_one] at hh
    exact (hh hxV).resolve_left hx
  · exact P.outside x hxV

lemma extend_section {c : Γ(Y,V)} (hc : β (ξ.app V c) = 1) (v : Γ(Z, ξ ⁻¹ᵁ Y.basicOpen c)ˣ) :
    ∃ s : Sections ξ, proj ξ v = res ξ s (Y.basicOpen c) := by
  let I := Option {U : Y.Opens // IsIso (ξ ∣_ U)}
  let F : I → Y.Opens := fun j => j.elim (Y.basicOpen c) Subtype.val
  have hf : ⊤ ≤ iSup F := by
    intro x _
    by_cases hx : x ∈ Y.basicOpen c
    · exact (le_iSup F none) hx
    obtain ⟨U, hx, hi⟩ := P.complementary hc x hx
    exact (le_iSup F (some ⟨U, hi⟩)) hx
  let u : ∀ j, Γ(Z, ξ ⁻¹ᵁ F j)ˣ := fun j => match j with | none => v | some _ => 1
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' (Q ξ) F ⊤ (fun _ => homOfLE le_top)
    hf (fun j => proj ξ (u j)) (by
      intro j k
      refine (proj_res ξ inf_le_left (u j)).symm.trans (Eq.trans ?_ (proj_res ξ inf_le_right (u k)))
      cases j with
      | none =>
        cases k with
        | none => rfl
        | some k =>
          exact (proj_zero_of_iso inf_le_right k.property _).trans
            (proj_zero_of_iso inf_le_right k.property _).symm
      | some j =>
        exact (proj_zero_of_iso inf_le_left j.property _).trans
          (proj_zero_of_iso inf_le_left j.property _).symm)
  exact ⟨s, (hs none).symm⟩

lemma unique_zero {c : Γ(Y,V)} (hc : β (ξ.app V c) = 1) (hs : res ξ s (Y.basicOpen c) = 0) : s = 0 := by
  refine TopCat.Presheaf.IsSheaf.section_ext (Q ξ).property ?_
  intro x _
  by_cases hx : x ∈ Y.basicOpen c
  · exact ⟨Y.basicOpen c, le_top, hx, hs.trans (res_zero ξ _).symm⟩
  obtain ⟨U, hx, hi⟩ := P.complementary hc x hx
  obtain ⟨W, hw, v, hv⟩ := lift_local ξ s x
  refine ⟨W ⊓ U, le_top, ⟨hw, hx⟩, ?_⟩
  change res ξ s _ = res ξ 0 _
  rw [← proj_shrink ξ inf_le_left hv, res_zero]
  exact proj_zero_of_iso inf_le_right hi _

lemma exists_display (w : Bˣ) : ∃ s, Displays ξ β s w := by
  obtain ⟨d, hd⟩ := P.red.onto w.val
  obtain ⟨e, he⟩ := P.red.onto (w⁻¹).val
  have h : β (d * e) = 1 := by rw [map_mul, hd, he, Units.mul_inv]
  obtain ⟨c, hc⟩ := (P.red.detect _).mp ⟨1, (map_one i).trans h.symm⟩
  change ξ.app V c = d * e at hc
  obtain ⟨v, hv⟩ := P.lift_unit hc.symm
  obtain ⟨s, hs⟩ := P.extend_section (by rwa [hc]) v
  exact ⟨s, c, d, e, v, hd, he, hc.symm, hv, hs⟩

lemma neg_display (h : Displays ξ β s w) : Displays ξ β (-s) w⁻¹ := by
  obtain ⟨c, d, e, v, hd, he, hc, hv, hp⟩ := h
  have hc' : e * d = ξ.app V c := (mul_comm e d).trans hc
  obtain ⟨u, hu⟩ := P.lift_unit hc'
  refine ⟨c, e, d, u, he, by rwa [inv_inv], hc', hu, ?_⟩
  have huv : u * v = up ξ (P.basic_unit c).unit := by
    ext
    change u.val * v.val = ξ.app _ (cut (Y.basicOpen_le c) c)
    rw [hu, hv, ← map_mul, hc', cut_app ξ (Y.basicOpen_le c)]
  rw [res_neg, ← hp, eq_neg_iff_add_eq_zero, ← proj_mul, huv, proj_up]

lemma lower_of_zero (h : Displays ξ β 0 w) : ∃ a, i a = w.val := by
  obtain ⟨c, d, e, v, hd, he, hc, hv, hp⟩ := h
  have h1 : β (ξ.app V c) = 1 := by rw [← hc, map_mul, hd, he, Units.mul_inv]
  obtain ⟨a, ha⟩ := lift_ratio ξ P.inj (hp.trans ((res_zero ξ _).trans (proj_one ξ _).symm))
  rw [inv_one, mul_one] at ha
  rw [← hd]
  exact P.descend h1 a.val ((congrArg Units.val ha).trans hv)

lemma zero_iff (h : Displays ξ β s w) : s = 0 ↔ ∃ a : Aˣ, i a.val = w.val := by
  constructor
  · rintro rfl
    obtain ⟨a, ha⟩ := P.lower_of_zero h
    have h' := P.neg_display h
    rw [neg_zero] at h'
    obtain ⟨b, hb⟩ := P.lower_of_zero h'
    obtain ⟨J, -, hJ⟩ := P.red.auxiliary
    have hn := hJ (a * b - 1) (by
      rw [map_sub, map_mul, map_one, ha, hb, Units.mul_inv, sub_self]
      exact J.zero_mem)
    have hu : IsUnit (a * b) := by simpa only [sub_add_cancel] using hn.isUnit_add_one
    exact ⟨(isUnit_of_mul_isUnit_left hu).unit, ha⟩
  · rintro ⟨a, ha⟩
    obtain ⟨c, d, e, v, hd, he, hc, hv, hp⟩ := h
    have h1 : β (ξ.app V c) = 1 := by rw [← hc, map_mul, hd, he, Units.mul_inv]
    have ha' : i (a⁻¹).val = (w⁻¹).val := by
      have hu : Units.map i.toMonoidHom a = w := Units.ext ha
      exact congrArg Units.val ((map_inv (Units.map i.toMonoidHom) a).trans (congrArg Inv.inv hu))
    obtain ⟨x, hx⟩ := (P.red.detect d).mp ⟨_, ha.trans hd.symm⟩
    obtain ⟨y, hy⟩ := (P.red.detect e).mp ⟨_, ha'.trans he.symm⟩
    change ξ.app V x = d at hx
    change ξ.app V y = e at hy
    have hxy : x * y = c := P.inj _ (by rw [map_mul, hx, hy, hc])
    have hu' : IsUnit (cut (Y.basicOpen_le c) x) := by
      have huu : IsUnit (cut (Y.basicOpen_le c) x * cut (Y.basicOpen_le c) y) := by
        rw [← map_mul, hxy]; exact P.basic_unit c
      exact isUnit_of_mul_isUnit_left huu
    have hv' : v = up ξ hu'.unit := by
      ext
      change v.val = ξ.app _ (cut (Y.basicOpen_le c) x)
      rw [hv, ← hx, cut_app ξ (Y.basicOpen_le c)]
    apply P.unique_zero h1
    rw [← hp, hv', proj_up]

lemma eq_iff (h : Displays ξ β s w) (h' : Displays ξ β t w') :
    s = t ↔ ∃ a : Aˣ, w.val * i a.val = w'.val := by
  rw [← neg_add_eq_zero, P.zero_iff ((P.neg_display h).add h')]
  refine exists_congr fun a => ?_
  change i a.val = (w⁻¹).val * w'.val ↔ _
  constructor
  · intro ha
    rw [ha, ← mul_assoc, Units.mul_inv, one_mul]
  · intro ha
    rw [← ha, ← mul_assoc, Units.inv_mul, one_mul]

end Patch
end Langlands.AlgebraicGeometry.NormalizationKernel
