import Langlands.Endoscopy.GenericIntertwining.FlagRepresentatives

/-! # Elimination in the target unipotent radical -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining
open SelfDualBlocks

universe g u

namespace FlagRepresentativesProof

variable {n : ℕ} {R : Type u} [Field R] {q s t : Fin n → ℤ}

private abbrev Mat (n : ℕ) (R : Type u) := Matrix (Fin n) (Fin n) R

/-- The entries outside the strict upper label blocks form the identity. -/
private def UpperOne (t : Fin n → ℤ) (X : Mat n R) : Prop :=
  ∀ i j, t j ≤ t i → X i j = (1 : Mat n R) i j

private theorem upperOne_iff {X : Mat n R} :
    UpperOne t X ↔ IsUpper t X ∧ IsUnitDiagonal t X := by
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, fun i j hij => h i j hij.ge⟩
    rw [h i j hij.le, Matrix.one_apply_ne]
    exact fun e => (ne_of_lt hij) (congrArg t e.symm)
  · rintro ⟨h, h'⟩ i j hij
    rcases hij.eq_or_lt with e | l
    · exact h' i j e.symm
    rw [h i j l, Matrix.one_apply_ne]
    exact fun e => (ne_of_lt l) (congrArg t e.symm)

private theorem vanish {X Y : Mat n R} (hX : UpperOne t X) (hY : UpperOne t Y)
    (i j : Fin n) (hij : t j ≤ t i) : ((X - 1) * Y) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : t k ≤ t i
  · rw [Matrix.sub_apply, hX i k hk, sub_self, zero_mul]
  · have hjk := lt_of_le_of_lt hij (lt_of_not_ge hk)
    rw [hY k j hjk.le, Matrix.one_apply_ne, mul_zero]
    exact fun e => hjk.ne (congrArg t e.symm)

/-- Subtract the strictly lower `q`-blocks of `(X - 1) * Y` from the identity. -/
private def step (q : Fin n → ℤ) (X Y : Mat n R) : Mat n R :=
  Matrix.of fun i j => (1 : Mat n R) i j - if q j < q i then ((X - 1) * Y) i j else 0

private def iterate (q : Fin n → ℤ) (X : Mat n R) : ℕ → Mat n R
  | 0 => 1
  | d+1 => step q X (iterate q X d)

private theorem upper_iterate {X : Mat n R} (hX : UpperOne t X) (d : ℕ) :
    UpperOne t (iterate q X d) := by
  induction d with
  | zero => exact fun _ _ _ => rfl
  | succ d ih =>
    intro i j hij
    simp [iterate, step, vanish hX ih i j hij]

private def above (t : Fin n → ℤ) (i : Fin n) := Finset.univ.filter fun j => t i < t j

private theorem smaller {i k : Fin n} (h : t i < t k) : (above t k).card < (above t i).card := by
  apply Finset.card_lt_card
  constructor
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans h (Finset.mem_filter.mp hj).2⟩
  · intro hsub
    have hm : k ∈ above t k := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact lt_irrefl _ (Finset.mem_filter.mp hm).2

/-- Row `i` depends only on rows with strictly larger `t`-labels. It stabilizes
by the time the iteration count reaches the number of such rows. -/
private theorem stable {X : Mat n R} (hX : UpperOne t X) (d : ℕ)
    (i : Fin n) (hi : (above t i).card ≤ d) (j : Fin n) :
    step q X (iterate q X d) i j = iterate q X d i j := by
  induction d generalizing i with
  | zero =>
    have hz : ((X - 1) * iterate q X 0) i j = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      have hk : t k ≤ t i := le_of_not_gt fun h =>
        Nat.not_lt_zero _ ((smaller h).trans_le hi)
      rw [Matrix.sub_apply, hX i k hk, sub_self, zero_mul]
    simp only [step, Matrix.of_apply, hz, ite_self, sub_zero]
    rfl
  | succ d ih =>
    have he : ((X - 1) * iterate q X (d+1)) i j = ((X - 1) * iterate q X d) i j := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : t k ≤ t i
      · rw [Matrix.sub_apply, hX i k hk, sub_self, zero_mul, zero_mul]
      · have hl := smaller (lt_of_not_ge hk)
        exact congrArg ((X - 1) i k * ·) (ih k (Nat.le_of_lt_succ (hl.trans_le hi)))
    change step q X (iterate q X (d+1)) i j = step q X (iterate q X d) i j
    simp only [step, Matrix.of_apply, he]

private theorem exists_elimination {X : Mat n R} (hX : UpperOne t X)
    (hord : ∀ i j, t i < t j → q i ≤ q j → s i < s j) :
    ∃ Y : Mat n R, UpperOne t Y ∧ IsLower q Y ∧ IsUnitDiagonal q Y ∧
      IsUpper q (X * Y) ∧ UpperOne s (X * Y) := by
  let Y := iterate q X n
  have hY : UpperOne t Y := upper_iterate hX n
  have hfix : step q X Y = Y := by
    ext i j
    apply stable hX
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hy (i j : Fin n) : Y i j =
      (1 : Mat n R) i j - if q j < q i then ((X - 1) * Y) i j else 0 :=
    congrArg (fun Z : Mat n R => Z i j) hfix.symm
  have hprod : X * Y = (X - 1) * Y + Y := by rw [sub_mul, one_mul, sub_add_cancel]
  have hq (i j) (hij : q j < q i) : (X * Y) i j = (1 : Mat n R) i j := by
    rw [hprod, Matrix.add_apply, hy, ite_eq_left hij, add_sub_cancel]
  refine ⟨Y, hY, ?_, ?_, ?_, ?_⟩
  · intro i j h
    rw [hy, ite_eq_right (not_lt_of_ge h.le), sub_zero, Matrix.one_apply_ne]
    exact fun e => h.ne (congrArg q e)
  · intro i j h
    rw [hy, ite_eq_right (not_lt_of_ge h.le), sub_zero]
  · intro i j h
    rw [hq i j h, Matrix.one_apply_ne]
    exact fun e => h.ne (congrArg q e.symm)
  · intro i j h
    by_cases hl : q j < q i
    · exact hq i j hl
    have ht : t j ≤ t i := le_of_not_gt fun h' => (not_lt_of_ge h) (hord i j h' (le_of_not_gt hl))
    rw [hprod, Matrix.add_apply, vanish hX hY i j ht, zero_add, hY i j ht]

end FlagRepresentativesProof

open FlagRepresentativesProof in
/-- Every Weyl integration class has a representative whose conjugate back to
the source lies in the prescribed coarse opposite radical. -/
theorem flagRepresentatives : FlagRepresentativesStatement.{g,u} := by
  rintro G _ _ D E w B ⟨R, _, n, ρ, q, s, t, hq, hord, hclosed, hB, hD, hE⟩ y
  let a := w.rep⁻¹ * (y : G) * w.rep
  have hX : UpperOne t (ρ a).val := upperOne_iff.mpr <| (hE a).mp <| by
    rw [show w.rep * a * w.rep⁻¹ = (y : G) by unfold a; group]
    exact y.property
  obtain ⟨Y, hY, hl, hd, hqXY, hsXY⟩ := exists_elimination hX hord
  let v : GeneralLinear n R := Matrix.GeneralLinearGroup.mk'' Y (by
    rw [det_eq_one_of_isLower hl hd]
    exact isUnit_one)
  have hv : v ∈ (shape q).oppositeUnipotentSubgroup R :=
    (mem_oppositeUnipotentSubgroup_iff R hq v).mpr ⟨hl, hd⟩
  have hp : ρ a * v ∈ (shape q).parabolic R := (mem_parabolic_iff R hq _).mpr hqXY
  -- Factor closure applies to `(ρ a * v) * v⁻¹`, whose product is in the image.
  have hr : v⁻¹ ∈ ρ.range := hclosed.right_mem hp
    ((shape q).oppositeUnipotentSubgroup R |>.inv_mem hv) (by
      rw [mul_inv_cancel_right]
      exact ⟨a, rfl⟩)
  obtain ⟨b, hb⟩ : v ∈ ρ.range := by simpa using ρ.range.inv_mem hr
  have hbB : b ∈ B := (hB b).mpr (hb.symm ▸ hv)
  have hbE : w.rep * b * w.rep⁻¹ ∈ E.N := (hE b).mpr <| by
    rw [hb]
    exact upperOne_iff.mp hY
  have hab : a * b ∈ D.N := (hD _).mpr <| by
    rw [map_mul, hb]
    exact upperOne_iff.mp hsXY
  let z : E.N := ⟨(w.rep * b * w.rep⁻¹)⁻¹, E.N.inv_mem hbE⟩
  have hz : w.rep⁻¹ * (z : G) * w.rep = b⁻¹ := by
    change w.rep⁻¹ * (w.rep * b * w.rep⁻¹)⁻¹ * w.rep = b⁻¹
    group
  refine ⟨z, ?_, hz.symm ▸ B.inv_mem hbB⟩
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  change MulAut.conj w.rep⁻¹ ((y : G) * (z : G)⁻¹) ∈ D.N
  rw [map_mul, map_inv (MulAut.conj w.rep⁻¹) (z : G), MulAut.conj_apply, MulAut.conj_apply,
    inv_inv w.rep, hz, inv_inv b]
  exact hab

end Langlands.Endoscopy.GenericIntertwining
