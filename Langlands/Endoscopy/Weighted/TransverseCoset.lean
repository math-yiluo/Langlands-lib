import Langlands.Endoscopy.Weighted.AuxiliaryUnit
import Langlands.Endoscopy.Weighted.TransverseExpansion

/-! # Root incidence in a translated coset of elliptic parameters -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LeviCoset
open CentralProjection Classical
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [PartialOrder ι] [OrderBot ι] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {G : LeviSpaces ι V}
  {I T : Type*} [CommGroup T] {D : CorootSystem I T} {M : Set I}
  {X : StableRows G D M} (C : LeviCoset X) (L : ι) (B : Node M)

/-- Elliptic parameters in the coset retaining all the prescribed roots. -/
def Retaining := {q : (C.lifts L).inducedElliptic // B.val ⊆ (C.node L q.val).val}

private theorem factor_index (q : (C.parameters L).Lift)
    (hq : B.val ⊆ (C.node L q).val) :
    centerIndex (C.lifts L).G ((C.lifts L).induced q) * D.incidenceIndex B (C.node L q) =
      (X.face L).Z.relIndex (D.center B.val) :=
  Subgroup.relIndex_mul_relIndex (X.face L).Z (D.center (C.node L q).val) (D.center B.val)
    (fun _ h => ⟨((X.face L).le h).1, fun i hi => ((X.face L).le h).2 i hi.1⟩)
    (fun _ h => ⟨h.1, fun i hi => h.2 i (hq hi)⟩)

/-- Translate by a point of the parameter coset lying in the prescribed centre.
All classes in this fibre are elliptic under the finite-index assumption. -/
theorem card_retaining
    (hb : B.val ⊆ (X.face L).roots.val)
    (hf : (X.face L).Z.relIndex (D.center B.val) ≠ 0)
    (hs : C.s ∈ D.center B.val ⊔ C.Y) :
    Nat.card (C.Retaining L B) = (X.face L).Z.relIndex (C.Y ⊓ D.center B.val) := by
  obtain ⟨t, ht, u, hu, htu⟩ := Subgroup.mem_sup.mp hs
  let p := QuotientGroup.mk' (X.face L).Z
  let K := C.Y ⊓ D.center B.val
  have rep (q : (C.parameters L).Lift) : p (C.rep L q) = q.val := q.property.choose_spec
  let f : C.Retaining L B → K.map p := fun q =>
    ⟨(p t)⁻¹ * p (C.rep L q.val.val), t⁻¹ * C.rep L q.val.val, by
      constructor
      · change t⁻¹ * (C.s * q.val.val.property.choose.val) ∈ C.Y
        rw [← htu, mul_assoc, inv_mul_cancel_left]
        exact C.Y.mul_mem hu q.val.val.property.choose.property
      · exact (D.center B.val).mul_mem ((D.center B.val).inv_mem ht)
          ⟨(C.rep_mem L _).1, fun i hi => (q.property hi).2⟩, by
      rw [map_mul, map_inv]⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro a b he
      have eq : (p t)⁻¹ * p (C.rep L a.val.val) = (p t)⁻¹ * p (C.rep L b.val.val) :=
        congrArg (fun x : K.map p => x.val) he
      have h := mul_left_cancel eq
      rw [rep, rep] at h
      exact Subtype.ext (Subtype.ext (Subtype.ext h))
    · rintro ⟨y, x, hx, rfl⟩
      let q : (C.parameters L).Lift := ⟨p (t * x), ⟨u⁻¹ * x, C.Y.mul_mem (C.Y.inv_mem hu) hx.1⟩, by
        change p (C.s * (u⁻¹ * x)) = p (t * x)
        rw [← htu, mul_assoc, mul_inv_cancel_left]⟩
      have he : (C.rep L q)⁻¹ * (t * x) ∈ (X.face L).Z := QuotientGroup.eq.mp (rep q)
      have hq : B.val ⊆ (C.node L q).val := by
        intro i hi
        refine ⟨hb hi, ?_⟩
        have h := ((X.face L).le he).2 i (hb hi)
        rw [map_mul, map_inv, inv_mul_eq_one, ((D.center B.val).mul_mem ht hx.2).2 i hi] at h
        exact h
      have hel := (mul_ne_zero_iff.mp ((C.factor_index L B q hq).trans_ne hf)).1
      refine ⟨⟨⟨q, hel⟩, hq⟩, Subtype.ext ?_⟩
      change (p t)⁻¹ * p (C.rep L q) = p x
      rw [show p (C.rep L q) = p (t * x) from rep q]
      rw [map_mul, inv_mul_cancel_left]
  rw [Nat.card_eq_of_bijective f hbij, ← Subgroup.relIndex_ker,
    show p.ker = (X.face L).Z from QuotientGroup.ker_mk' _]

/-- Ordinary table with constant value precisely on the prescribed incidence. -/
def incidenceTable (z : ℂ) (R : Node M) : ℂ := if B.val ⊆ R.val then z else 0

theorem evaluate_incidence [Finite I] (z : ℂ)
    (hb : B.val ⊆ (X.face L).roots.val)
    (hf : (X.face L).Z.relIndex (D.center B.val) ≠ 0)
    (hs : D.center B.val ⊔ C.Y = D.center M) :
    C.evaluate (incidenceTable B z) L = z := by
  let W (R : Node M) := R.val ⊆ (X.face L).roots.val
  have hn (R : Node M) (hr : W R) (ht : B.val ⊆ R.val) : D.incidenceIndex B R ≠ 0 := by
    have ha : (X.face L).Z ≤ D.center R.val :=
      fun _ h => ⟨((X.face L).le h).1, fun i hi => ((X.face L).le h).2 i (hr hi)⟩
    have hk : D.center R.val ≤ D.center B.val := fun _ h => ⟨h.1, fun i hi => h.2 i (ht hi)⟩
    rw [← Subgroup.relIndex_mul_relIndex _ _ _ ha hk] at hf
    exact (mul_ne_zero_iff.mp hf).2
  have hu := D.stable_incidence B W (fun _ hr _ _ hi => hr hi.1) (incidenceTable B z) z
    (fun _ _ => rfl) hn
  let P (q : (C.lifts L).inducedElliptic) := B.val ⊆ (C.node L q.val).val
  let n := (X.face L).Z.relIndex (D.center B.val)
  let m := (C.lifts L).leviIndex
  have he (q : (C.lifts L).inducedElliptic) :
      ((C.lifts L).coefficient q : ℂ) *
        (D.tower (D.finiteLifts M)).stable (incidenceTable B z) (C.node L q.val) =
      if P q then (m : ℂ) * z / n else 0 := by
    rw [hu (C.node L q.val) (fun _ hi => hi.1), CorootSystem.incidenceValue]
    by_cases hq : P q
    · have h : (C.lifts L).ambientIndex q * D.incidenceIndex B (C.node L q.val) = n :=
        C.factor_index L B q.val hq
      rw [ite_eq_left hq, ite_eq_left hq, EndoscopicLifts.coefficient, Rat.cast_div,
        Rat.cast_natCast, Rat.cast_natCast, div_mul_div_comm, ← h, Nat.cast_mul]
    · rw [ite_eq_right hq, ite_eq_right hq, mul_zero]
  have hc : Nat.card (C.Retaining L B) * m = n := by
    rw [C.card_retaining L B hb hf (hs.symm ▸ C.mem)]
    have hm : m = (C.Y ⊓ D.center B.val).relIndex (D.center B.val) := by
      change C.Y.relIndex (D.center M) = _
      rw [← hs, Subgroup.relIndex_sup_right, Subgroup.inf_relIndex_right]
    rw [hm]
    exact Subgroup.relIndex_mul_relIndex _ _ _
      (le_inf (C.below L) (fun _ h => ⟨((X.face L).le h).1,
        fun i hi => ((X.face L).le h).2 i (hb hi)⟩)) inf_le_right
  change Nat.card (Subtype P) * m = n at hc
  simp only [evaluate, endoscopic, EndoscopicLifts.expand, he]
  rw [← Finset.sum_filter, Finset.sum_subtype _ (p := P) (fun q => by simp), Finset.sum_const,
    Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, ← mul_div_assoc, ← mul_assoc,
    ← Nat.cast_mul, hc, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hf)]

end Langlands.Endoscopy.Weighted.LeviCoset
