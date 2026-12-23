import Langlands.Endoscopy.Weighted.TrivialExpansion

/-! # The full elliptic expansion of a root incidence condition -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CentralProjection.CorootSystem
open Classical

variable {I T : Type*} [CommGroup T] {M : Set I} (D : CorootSystem I T)
  (B R : Node M)

/-- The index of the node center in the center of the prescribed roots,
when these roots belong to the node. -/
def incidenceIndex : ℕ := (D.center R.val).relIndex (D.center B.val)

theorem incidenceIndex_child (q : (D.parameters R).Lift) (hq : B.val ⊆ (D.child R q).val) :
    (D.center R.val).relIndex (D.center (D.child R q).val) *
      D.incidenceIndex B (D.child R q) = D.incidenceIndex B R :=
  Subgroup.relIndex_mul_relIndex _ _ _ (fun _ h => ⟨h.1, fun i hi => h.2 i hi.1⟩)
    (fun _ h => ⟨h.1, fun i hi => h.2 i (hq hi)⟩)

/-- Count classes, retaining the multiplicity of each child system. -/
theorem card_retaining (hb : B.val ⊆ R.val) (hf : D.incidenceIndex B R ≠ 0) :
    Nat.card {q : (D.lifts R).inducedElliptic // B.val ⊆ (D.child R q.val).val} =
      D.incidenceIndex B R := by
  let p := QuotientGroup.mk' (D.center R.val)
  let K := D.center B.val
  let Q := {q : (D.lifts R).inducedElliptic // B.val ⊆ (D.child R q.val).val}
  let f : Q → K.map p := fun q => ⟨q.val.val.val, (D.rep R q.val.val).val,
    ⟨(D.rep R q.val.val).property.1, fun _ hi => (q.property hi).2⟩, D.rep_class R q.val.val⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro a b he
      exact Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun t : K.map p => t.val) he)))
    · rintro ⟨y, x, hx, rfl⟩
      have hx' : x ∈ D.center M := ⟨hx.1, fun i hi => hx.2 i (B.property hi)⟩
      let q : (D.parameters R).Lift := ⟨p x, ⟨x, hx'⟩, by
        change QuotientGroup.mk ((1 : T) * x) = QuotientGroup.mk x
        rw [one_mul]⟩
      have he : (D.rep R q).val⁻¹ * x ∈ D.center R.val := QuotientGroup.eq.mp (D.rep_class R q)
      have hq : B.val ⊆ (D.child R q).val := by
        intro i hi
        refine ⟨hb hi, ?_⟩
        have h := he.2 i (hb hi)
        rw [map_mul, map_inv, inv_mul_eq_one, hx.2 i hi] at h
        exact h
      have hel := (mul_ne_zero_iff.mp ((D.incidenceIndex_child B R q hq).trans_ne hf)).1
      exact ⟨⟨⟨q, hel⟩, hq⟩, rfl⟩
  rw [Nat.card_eq_of_bijective f hbij, ← Subgroup.relIndex_ker,
    show p.ker = D.center R.val from QuotientGroup.ker_mk' _]
  rfl

/-- The stable candidate for a constant ordinary value on nodes containing `B`. -/
def incidenceValue (z : ℂ) (R : Node M) : ℂ :=
  if B.val ⊆ R.val then z / (D.incidenceIndex B R : ℂ) else 0

variable [Finite I]
attribute [local instance] ellipticFintype

theorem reconstruct_incidence (z : ℂ) (hf : B.val ⊆ R.val → D.incidenceIndex B R ≠ 0) :
    D.reconstruct (D.incidenceValue B z) R = if B.val ⊆ R.val then z else 0 := by
  let P (q : (D.lifts R).inducedElliptic) := B.val ⊆ (D.child R q.val).val
  have he (q : (D.lifts R).inducedElliptic) :
      ((D.lifts R).coefficient q : ℂ) * D.incidenceValue B z (D.child R q.val) =
        if P q then z / (D.incidenceIndex B R : ℂ) else 0 := by
    unfold incidenceValue
    by_cases hq : P q
    · have h : (D.lifts R).leviIndex = 1 := Subgroup.relIndex_self _
      have hi : (D.lifts R).ambientIndex q * D.incidenceIndex B (D.child R q.val) =
          D.incidenceIndex B R := D.incidenceIndex_child B R q.val hq
      rw [ite_eq_left hq, ite_eq_left hq, EndoscopicLifts.coefficient, h, Nat.cast_one, one_div,
        Rat.cast_inv, Rat.cast_natCast, ← hi, Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv,
        mul_inv_rev, mul_comm, mul_assoc]
    · rw [ite_eq_right hq, ite_eq_right hq, mul_zero]
  simp only [reconstruct, EndoscopicLifts.expand, he]
  by_cases hb : B.val ⊆ R.val
  · have hn : (D.incidenceIndex B R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hf hb)
    rw [ite_eq_left hb, ← Finset.sum_filter, Finset.sum_subtype _ (p := P)
      (fun q => by simp), Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      D.card_retaining B R hb (hf hb), nsmul_eq_mul, mul_div_cancel₀ _ hn]
  · have hp (q) : ¬ P q := fun h => hb fun _ hi => (h hi).1
    simp [hp, hb]

/-- Invert the expansion on any family closed under proper elliptic lifts. -/
theorem stable_incidence (W : Node M → Prop)
    (closed : ∀ R, W R → ∀ q : D.Proper R, W (D.child R q.val.val))
    (J : Node M → ℂ) (z : ℂ)
    (hj : ∀ R, W R → J R = if B.val ⊆ R.val then z else 0)
    (hf : ∀ R, W R → B.val ⊆ R.val → D.incidenceIndex B R ≠ 0) :
    ∀ R, W R → (D.tower (D.finiteLifts M)).stable J R = D.incidenceValue B z R :=
  D.stable_of_reconstruct W closed J _ fun R h =>
    (D.reconstruct_incidence B R z (hf R h)).trans (hj R h).symm

end Langlands.Endoscopy.Weighted.CentralProjection.CorootSystem
