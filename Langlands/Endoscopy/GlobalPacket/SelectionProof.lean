import Langlands.Endoscopy.GlobalPacket.Selection

/-! # Selection tested on the block generators -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.GlobalPacket
open Langlands.Global Packet Parameter.GlobalGL

universe u v w t r

private theorem parity_injective : Function.Injective parityCharacter := by
  intro x y
  have h : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;> norm_num [parityCharacter]

/-- A linear functional on the coordinate space is determined by its values on
the occurrence basis. -/
private theorem expand {ι : Type*} [Fintype ι] (L : A ι →ₗ[ZMod 2] ZMod 2) (x : A ι) :
    L x = ∑ i, x i * L (e i) := by
  have hx : x = ∑ i, x i • e i := by
    funext j
    simp [Finset.sum_apply, e]
  conv_lhs => rw [hx]
  simp only [map_sum, map_smul, smul_eq_mul]

section
variable {E : Type u} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
  {c : E ≃+* E} {s : Blocks c} {R : PairFactors s}
  {V : Type w} {K : V → Type v} [∀ v, Fintype (K v)] {Irr : V → Type t}
  (D : ∀ v, Localization s (K v))
  {P : ∀ v, PairedPacket.{t,v,r} (Irr v) (D v).family.Full} (π : Restricted P) (h : R.Signs)

/-- The discrepancy between the global pairing and the root-number character,
recorded on representatives as a functional with values in `ZMod 2`. -/
private def discrepancy : A s.Index →ₗ[ZMod 2] ZMod 2 :=
  (characterParity (Localization.pairing D π) - characterParity h.epsilon).comp
    s.family.centralRelations.mkQ

private theorem eq_iff (x : A s.Index) :
    Localization.pairing D π (s.family.centralRelations.mkQ x) =
        h.epsilon (s.family.centralRelations.mkQ x) ↔
      discrepancy D π h x = 0 := by
  rw [← characterParity_spec (Localization.pairing D π) (s.family.centralRelations.mkQ x),
    ← characterParity_spec h.epsilon (s.family.centralRelations.mkQ x),
    parity_injective.eq_iff, discrepancy, LinearMap.comp_apply, LinearMap.sub_apply,
    sub_eq_zero]

private theorem gen_iff (i : s.Index) (b : ZMod 2) :
    Localization.pairing D π (s.family.gen i) = parityCharacter b * h.epsilon (s.family.gen i) ↔
      discrepancy D π h (e i) = b := by
  rw [← characterParity_spec (Localization.pairing D π) (s.family.gen i),
    ← characterParity_spec h.epsilon (s.family.gen i), ← AddChar.map_add_eq_mul,
    parity_injective.eq_iff, discrepancy, LinearMap.comp_apply, LinearMap.sub_apply,
    sub_eq_iff_eq_add]
  rfl

private theorem det_e (i : s.Index) : s.family.det (e i) = (i.val.degree : ZMod 2) := by
  change (∑ j, e i j * (s.family.dim j : ZMod 2)) = _
  simp only [e, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

private theorem test_iff_discrepancy (x : A s.Index) :
    Test (R := R) D π x ↔ discrepancy D π h x = 0 :=
  (test_iff D π h x).trans (eq_iff D π h x)

private theorem rowTest_iff_discrepancy (a : ZMod 2) :
    RowTest (R := R) D π a ↔ ∀ i, discrepancy D π h (e i) = a * s.family.det (e i) := by
  rw [rowTest_iff D π h a]
  refine forall_congr' fun i => ?_
  rw [gen_iff D π h, det_e]

/-- On the common quotient, selection is the untwisted row test. -/
theorem selected_iff_rowTest : Selected D π h ↔ RowTest (R := R) D π 0 := by
  rw [selected_iff D π h, rowTest_iff_discrepancy D π h]
  simp only [test_iff_discrepancy D π h, zero_mul]
  constructor
  · intro hx i
    exact hx (e i)
  · intro hx x
    rw [expand (discrepancy D π h)]
    simp [hx]

/-- On the connected even orthogonal quotient, selection is the row test with
one determinant twist common to all rows. -/
theorem selectedEven_iff_rowTest (hz : s.family.det (z s.Index) = 0) :
    SelectedEven D π h hz ↔ ∃ a, RowTest (R := R) D π a := by
  rw [selectedEven_iff D π h hz]
  simp only [test_iff_discrepancy D π h, rowTest_iff_discrepancy D π h]
  constructor
  · intro hx
    by_cases hd : ∃ y, s.family.det y = 1
    · obtain ⟨y, hy⟩ := hd
      refine ⟨discrepancy D π h y, fun i => ?_⟩
      have hm : e i - s.family.det (e i) • y ∈ s.family.plus := by
        change s.family.det _ = 0
        rw [map_sub, map_smul, hy, smul_eq_mul, mul_one, sub_self]
      have he := hx ⟨_, hm⟩
      rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at he
      rw [he, mul_comm]
    · refine ⟨0, fun i => ?_⟩
      have h0 : s.family.det (e i) = 0 := by
        rcases (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) (s.family.det (e i)) with h' | h'
        · exact h'
        · exact absurd ⟨e i, h'⟩ hd
      rw [zero_mul]
      exact hx ⟨e i, h0⟩
  · rintro ⟨a, ha⟩ x
    have hx : s.family.det x.val = 0 := x.property
    rw [expand (discrepancy D π h)]
    rw [expand s.family.det] at hx
    simp only [ha]
    calc ∑ i, x.val i * (a * s.family.det (e i))
        = a * ∑ i, x.val i * s.family.det (e i) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hx, mul_zero]

end

/-- The generator criterion for global selection: the untwisted row test on the
common quotient, and the row test up to one common determinant twist on the
connected even orthogonal quotient. -/
theorem selectionTest : SelectionTestStatement.{u, v, w, t, r} := by
  intro E _ _ _ c s R V K _ Irr D P π h
  exact ⟨selected_iff_rowTest D π h, fun hz => selectedEven_iff_rowTest D π h hz⟩

end Langlands.Endoscopy.GlobalPacket
