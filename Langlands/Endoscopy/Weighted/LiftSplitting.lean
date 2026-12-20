import Langlands.Endoscopy.Weighted.EndoscopicLifts
import Mathlib.Algebra.Group.Subgroup.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Restriction of a coset of endoscopic lifts to two Levi subgroups -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LiftCoset

variable {T : Type*} [CommGroup T] {C A B : LiftCoset T}

/-- Restriction keeps the Levi coset and enlarges the subgroup by which we divide. -/
structure Projects (C A : LiftCoset T) : Prop where
  param : C.s = A.s
  levi : C.fixedM = A.fixedM
  ambient : C.fixedG ≤ A.fixedG

/-- The class of an explicit representative. -/
def ofMem (C : LiftCoset T) (x : T) (hx : x ∈ C.fixedM) : C.Lift :=
  ⟨QuotientGroup.mk (C.s * x), ⟨x, hx⟩, rfl⟩

/-- The projection on the full coset, before testing ellipticity. -/
def Projects.project (p : C.Projects A) (q : C.Lift) : A.Lift :=
  A.ofMem q.property.choose.val (p.levi ▸ q.property.choose.property)

theorem Projects.project_mk (p : C.Projects A) (q : C.Lift) (z : T)
    (hz : QuotientGroup.mk z = q.val) : QuotientGroup.mk z = (p.project q).val := by
  change QuotientGroup.mk z = QuotientGroup.mk (A.s * _)
  rw [← p.param]
  exact QuotientGroup.eq.mpr (p.ambient (QuotientGroup.eq.mp (hz.trans q.property.choose_spec.symm)))

variable (p : C.Projects A) (r : C.Projects B)

/-- The simultaneous fibre over the two indicated classes. -/
def Fibre (a : A.Lift) (b : B.Lift) := {q : C.Lift // p.project q = a ∧ r.project q = b}

theorem fibre_nonempty (h : A.fixedG ⊔ B.fixedG = C.fixedM) (a : A.Lift) (b : B.Lift) :
    Nonempty (Fibre p r a b) := by
  obtain ⟨x,hx⟩ := a.property
  obtain ⟨y,hy⟩ := b.property
  have hxy : x.val⁻¹ * y.val ∈ A.fixedG ⊔ B.fixedG := by
    rw [h]
    exact C.fixedM.mul_mem (C.fixedM.inv_mem (p.levi.symm ▸ x.property)) (r.levi.symm ▸ y.property)
  obtain ⟨u, hu, v, hv, huv⟩ := Subgroup.mem_sup.mp hxy
  let q := C.ofMem (x.val * u) (p.levi.symm ▸ A.fixedM.mul_mem x.property (A.fixed_le hu))
  have e : QuotientGroup.mk (C.s * (x.val * u)) = q.val := rfl
  refine ⟨⟨q, Subtype.ext ?_, Subtype.ext ?_⟩⟩
  · rw [← p.project_mk _ _ e, ← hx, p.param, ← mul_assoc, QuotientGroup.mk_mul,
      (QuotientGroup.eq_one_iff _).mpr hu, mul_one]
  · have he : x.val * u = y.val * v⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq.mpr huv, ← mul_assoc, mul_inv_cancel_left]
    rw [← r.project_mk _ _ e, ← hy, he, r.param, ← mul_assoc, QuotientGroup.mk_mul,
      (QuotientGroup.eq_one_iff _).mpr (B.fixedG.inv_mem hv), mul_one]

/-- All fibres are torsors for the intersection modulo the ambient fixed centre. -/
theorem fibre_card (h : A.fixedG ⊔ B.fixedG = C.fixedM) (a : A.Lift) (b : B.Lift) :
    Nat.card (Fibre p r a b) = C.fixedG.relIndex (A.fixedG ⊓ B.fixedG) := by
  obtain ⟨q⟩ := fibre_nonempty p r h a b
  let z := C.s * q.val.property.choose.val
  have ez : QuotientGroup.mk z = q.val.val := q.val.property.choose_spec
  let K := (A.fixedG ⊓ B.fixedG).map (QuotientGroup.mk' C.fixedG)
  have mem (t : Fibre p r a b) : q.val.val⁻¹ * t.val.val ∈ K := by
    let w := C.s * t.val.property.choose.val
    have ew : QuotientGroup.mk w = t.val.val := t.val.property.choose_spec
    refine ⟨z⁻¹ * w, ⟨QuotientGroup.eq.mp ?_, QuotientGroup.eq.mp ?_⟩, ?_⟩
    · rw [p.project_mk _ _ ez, p.project_mk _ _ ew, q.property.1, t.property.1]
    · rw [r.project_mk _ _ ez, r.project_mk _ _ ew, q.property.2, t.property.2]
    · rw [map_mul, map_inv, ← ez, ← ew]; rfl
  let f : Fibre p r a b → K := fun t => ⟨_, mem t⟩
  have hf : Function.Bijective f := by
    constructor
    · intro t u ht
      exact Subtype.ext (Subtype.ext (mul_left_cancel (congrArg Subtype.val ht)))
    · rintro ⟨_, x, hx, rfl⟩
      have hxM : x ∈ C.fixedM := p.levi.symm ▸ A.fixed_le hx.1
      let t := C.ofMem (q.val.property.choose.val * x)
        (C.fixedM.mul_mem q.val.property.choose.property hxM)
      have et : QuotientGroup.mk (z * x) = t.val := by
        dsimp [z, t, ofMem]; rw [mul_assoc]
      have ha : p.project t = a := by
        apply Subtype.ext
        rw [← p.project_mk _ _ et, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr hx.1,
          mul_one, p.project_mk _ _ ez, q.property.1]
      have hb : r.project t = b := by
        apply Subtype.ext
        rw [← r.project_mk _ _ et, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr hx.2,
          mul_one, r.project_mk _ _ ez, q.property.2]
      refine ⟨⟨t, ha, hb⟩, Subtype.ext ?_⟩
      change q.val.val⁻¹ * t.val = QuotientGroup.mk x
      rw [← et, QuotientGroup.mk_mul, ez, inv_mul_cancel_left]
  refine (Nat.card_congr (Equiv.ofBijective _ hf)).trans ?_
  unfold K
  rw [← Subgroup.relIndex_ker, QuotientGroup.ker_mk']

section Index

variable {X X' Y Y' G H : Subgroup T}

private theorem index_step (hX : X ≤ X') (Y : Subgroup T) :
    (X ⊓ Y).relIndex (X' ⊓ Y) * (X ⊔ Y).relIndex (X' ⊔ Y) = X.relIndex X' := by
  have h : (X ⊔ Y).relIndex (X' ⊔ Y) = (X ⊔ Y).relIndex X' := by
    rw [← Subgroup.relIndex_sup_right X' (X ⊔ Y), ← sup_assoc, sup_eq_left.mpr hX]
  have k : (X ⊓ Y).relIndex (X' ⊓ Y) = X.relIndex (X' ⊓ Y) := by
    rw [← Subgroup.inf_relIndex_right X (X' ⊓ Y), ← inf_assoc, inf_eq_left.mpr hX]
  rw [h, k, ← Subgroup.inf_relIndex_right (X ⊔ Y) X', sup_inf_assoc_of_le _ hX,
    inf_comm Y X', ← Subgroup.relIndex_sup_left (X' ⊓ Y) X]
  exact Subgroup.relIndex_mul_relIndex _ _ _ le_sup_left (sup_le hX inf_le_left)

/-- Index multiplicativity for two subgroups and their product and intersection. -/
theorem index_square (hX : X ≤ X') (hY : Y ≤ Y') :
    (X ⊓ Y).relIndex (X' ⊓ Y') * (X ⊔ Y).relIndex (X' ⊔ Y') =
      X.relIndex X' * Y.relIndex Y' := by
  have h := index_step hY X'
  rw [inf_comm Y, inf_comm Y', sup_comm Y, sup_comm Y'] at h
  rw [← index_step hX Y, ← h, mul_mul_mul_comm,
    Subgroup.relIndex_mul_relIndex _ _ _ (inf_le_inf_right _ hX) (inf_le_inf_left _ hY),
    Subgroup.relIndex_mul_relIndex _ _ _ (sup_le_sup_right hX _) (sup_le_sup_left hY _)]

end Index

/-- If the two restricted classes are elliptic, every point of the simultaneous
fibre is elliptic. Multiplying its coefficient by the size of the fibre and the
stable index correction gives the two restricted coefficients. -/
theorem fibre_weight (a : A.Lift) (b : B.Lift) {X Y H : Subgroup T}
    (h : A.fixedG ⊔ B.fixedG = C.fixedM)
    (hfin : C.fixedG.relIndex (A.fixedG ⊓ B.fixedG) ≠ 0)
    (hX : A.fixedG ≤ X) (hY : B.fixedG ≤ Y)
    (ha : A.fixedG.relIndex X ≠ 0) (hb : B.fixedG.relIndex Y ≠ 0)
    (hG : C.fixedG ≤ H) (hH : H ≤ X ⊓ Y) :
    C.fixedG.relIndex H ≠ 0 ∧ H.relIndex (X ⊓ Y) ≠ 0 ∧
    let m := (C.fixedM.relIndex (X ⊔ Y) : ℚ)
    (Nat.card (Fibre p r a b) : ℚ) * (m / C.fixedG.relIndex H / H.relIndex (X ⊓ Y)) =
      (m / A.fixedG.relIndex X) * (m / B.fixedG.relIndex Y) := by
  have hs := index_square hX hY
  rw [h] at hs
  have he : C.fixedG.relIndex H * H.relIndex (X ⊓ Y) =
      C.fixedG.relIndex (A.fixedG ⊓ B.fixedG) * (A.fixedG ⊓ B.fixedG).relIndex (X ⊓ Y) := by
    rw [Subgroup.relIndex_mul_relIndex _ _ _ hG hH,
      Subgroup.relIndex_mul_relIndex _ _ _ (le_inf p.ambient r.ambient) (inf_le_inf hX hY)]
  have hn : (A.fixedG ⊓ B.fixedG).relIndex (X ⊓ Y) ≠ 0 :=
    left_ne_zero_of_mul (hs.symm ▸ mul_ne_zero ha hb)
  have hk := mul_ne_zero_iff.mp (he.symm ▸ mul_ne_zero hfin hn :
    C.fixedG.relIndex H * H.relIndex (X ⊓ Y) ≠ 0)
  refine ⟨hk.1, hk.2, ?_⟩
  dsimp only
  rw [fibre_card p r h]
  have ha' : (A.fixedG.relIndex X : ℚ) ≠ 0 := by exact_mod_cast ha
  have hb' : (B.fixedG.relIndex Y : ℚ) ≠ 0 := by exact_mod_cast hb
  have hc' : (C.fixedG.relIndex H : ℚ) ≠ 0 := by exact_mod_cast hk.1
  have hd' : (H.relIndex (X ⊓ Y) : ℚ) ≠ 0 := by exact_mod_cast hk.2
  field_simp
  norm_cast
  rw [mul_assoc _ _ (B.fixedG.relIndex Y), ← hs, mul_assoc _ _ (H.relIndex (X ⊓ Y)), he]
  ring

end Langlands.Endoscopy.Weighted.LiftCoset
