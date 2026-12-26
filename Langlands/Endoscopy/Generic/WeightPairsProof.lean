import Langlands.Endoscopy.Generic.WeightPairs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-! # Ordered pairs in two copies of the domain -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Matrix Module
namespace WeightPairs
variable {F : Type} [Field F] [CharZero F] {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

def Good (ε : F) (w : ι → ℤ) (i j : ι) : Prop :=
  (w i + w j = 0 ∨ w i + w j = 1) ∧ (i ≠ j ∨ ε = -1)

omit [CharZero F] in
theorem surj (ε : F) (w : ι → ℤ) (opp : ∀ i, ∃ j, w i + w j = 0)
    (small : ∃ a b, a ≠ b ∧ (w a = 0 ∨ w a = 1) ∧ (w b = 0 ∨ w b = 1)) :
    Function.Surjective (fun p : {p : ι × ι // Good ε w p.1 p.2} => p.val.1) := by
  obtain ⟨a,b,hab,ha,hb⟩ := small
  let P := {p : ι × ι // Good ε w p.1 p.2}
  let f : P → ι := fun p => p.val.1
  have hsurj : Function.Surjective f := by
    intro i
    by_cases hi : w i = 0
    · by_cases e : i = a
      · subst i
        exact ⟨⟨(a,b), by change Good ε w a b; exact ⟨by omega, Or.inl hab⟩⟩, rfl⟩
      · exact ⟨⟨(i,a), by change Good ε w i a; exact ⟨by omega, Or.inl e⟩⟩, rfl⟩
    obtain ⟨j,hj⟩ := opp i
    have hij : i ≠ j := by rintro rfl; omega
    exact ⟨⟨(i,j), ⟨Or.inl hj, Or.inl hij⟩⟩, rfl⟩
  exact hsurj

omit [CharZero F] in
theorem count (ε : F) (w : ι → ℤ) (opp : ∀ i, ∃ j, w i + w j = 0)
    (small : ∃ a b, a ≠ b ∧ (w a = 0 ∨ w a = 1) ∧ (w b = 0 ∨ w b = 1))
    [Fintype {p : ι × ι // Good ε w p.1 p.2}] :
    Fintype.card ι ≤ Fintype.card {p : ι × ι // Good ε w p.1 p.2} ∧
      (ε = -1 → Fintype.card ι < Fintype.card {p : ι × ι // Good ε w p.1 p.2}) := by
  have hsurj := surj ε w opp small
  obtain ⟨a,b,hab,ha,hb⟩ := small
  let P := {p : ι × ι // Good ε w p.1 p.2}
  let f : P → ι := fun p => p.val.1
  refine ⟨Fintype.card_le_of_surjective f hsurj, fun hs =>
    Fintype.card_lt_of_surjective_not_injective f hsurj ?_⟩
  intro hinj
  have unique (i j k : ι) (hj : w i + w j = 0 ∨ w i + w j = 1)
      (hk : w i + w k = 0 ∨ w i + w k = 1) : j = k := by
    let p : P := ⟨(i,j), hj, Or.inr hs⟩
    let q : P := ⟨(i,k), hk, Or.inr hs⟩
    exact congrArg (fun u : P => u.val.2) (hinj (show f p = f q from rfl))
  apply hab
  by_cases e : w a = 0
  · exact unique a a b (by omega) (by omega)
  by_cases e' : w b = 0
  · exact unique b a b (by omega) (by omega)
  obtain ⟨i,hi⟩ := opp a
  exact unique i a b (by omega) (by omega)

theorem bound (T : V →ₗ[F] Matrix ι ι F) (ε : F) (w : ι → ℤ)
    (hT : ∀ i j, w i + w j = 0 ∨ w i + w j = 1 →
      single i j 1 - ε • single j i 1 ∈ LinearMap.range T)
    [Fintype {p : ι × ι // Good ε w p.1 p.2}] :
    Fintype.card {p : ι × ι // Good ε w p.1 p.2} ≤ 2 * finrank F V := by
  classical
  let P := {p : ι × ι // Good ε w p.1 p.2}
  let s := Fintype.equivFin ι
  let left (p : P) := s p.val.1 ≤ s p.val.2
  let : DecidablePred left := fun p => inferInstanceAs (Decidable (s p.val.1 ≤ s p.val.2))
  choose v hv using fun p : P => hT p.val.1 p.val.2 p.property.1
  let u (p : P) : V × V := if left p then (v p,0) else (0,v p)
  let r (p : P) : V × V →ₗ[F] F :=
    { toFun := fun z => T (if left p then z.1 else z.2) p.val.1 p.val.2
      map_add' := by intro x y; split <;> simp
      map_smul' := by intro c x; split <;> simp }
  have eval (p q : P) : r p (u q) = if left p ↔ left q then
      (single q.val.1 q.val.2 1 - ε • single q.val.2 q.val.1 1 : Matrix ι ι F) p.val.1 p.val.2
      else 0 := by
    by_cases hp : left p <;> by_cases hq : left q <;> simp [r, u, hp, hq, hv]
  have diag (p : P) : r p (u p) ≠ 0 := by
    rw [eval, ite_eq_left Iff.rfl]
    by_cases h : p.val.1 = p.val.2
    · have hs := p.property.2.resolve_left (not_not.mpr h)
      simp [h, hs, sub_neg_eq_add, one_add_one_eq_two]
    · simp [h]
  have off (p q : P) (hne : q ≠ p) : r p (u q) = 0 := by
    rw [eval]
    split
    · rename_i he
      have h : ¬(q.val.1 = p.val.1 ∧ q.val.2 = p.val.2) := fun e =>
        hne (Subtype.ext (Prod.ext e.1 e.2))
      have h' : ¬(q.val.2 = p.val.1 ∧ q.val.1 = p.val.2) := by
        rintro ⟨ha,hb⟩
        unfold left at he
        rw [ha,hb] at he
        have heq := s.injective (le_antisymm (by omega : s p.val.1 ≤ s p.val.2) (by omega))
        exact h ⟨hb.trans heq.symm, ha.trans heq⟩
      simp [h,h']
    · rfl
  have hli : LinearIndependent F u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg p
    have eg := congrArg (r p) hg
    rw [map_sum, Finset.sum_eq_single p, map_smul, map_zero, smul_eq_mul] at eg
    · exact (mul_eq_zero.mp eg).resolve_right (diag p)
    · intro q _ hq
      rw [map_smul, off p q hq, smul_zero]
    · simp
  simpa only [finrank_prod, two_mul] using hli.fintype_card_le_finrank

end WeightPairs

/-- Count ordered pairs in separate copies for the two orientations. -/
theorem weightPairs : WeightPairsStatement := by
  classical
  intro F _ _ ι _ _ V _ _ _ T ε w opp small hT
  obtain ⟨hle,hlt⟩ := WeightPairs.count ε w opp small
  have hb := WeightPairs.bound T ε w hT
  exact ⟨hle.trans hb, fun hs => (hlt hs).trans_le hb⟩

end Langlands.Endoscopy.Generic
