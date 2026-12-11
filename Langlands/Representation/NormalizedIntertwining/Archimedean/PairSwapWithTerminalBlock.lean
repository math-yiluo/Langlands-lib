import Langlands.Representation.NormalizedIntertwining.Archimedean.AppendInducedSurjection

/-! # A pair swap with a fixed terminal block -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Two ordered positive ranks with a specified total rank. -/
abbrev orderedPairInducingShape {a b N : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N) :=
  prependInducingShape a ha (repeatedShape 0 b hb (Nat.one_mul b)) h

variable {F : Type} [RCLike F]

/-- The two coefficients in their given order. -/
abbrev orderedPairInducingBlocks {a b N : ℕ} {ha : 0 < a} {hb : 0 < b} {h : a + b = N}
    (A : Block F a) (B : Block F b) : Blocks F (orderedPairInducingShape ha hb h) :=
  prependInducingBlocks (hd := ha) (hM := h)
    (B := repeatedShape 0 b hb (Nat.one_mul b)) A (fun _ => B)

/-- A surjective pair swap lifts to a swap of the first two blocks with the
last block and its complex shift fixed. -/
def PairSwapWithTerminalBlockFor (F : Type) [RCLike F] : Prop :=
  ∀ (a b c N : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + (b + c) = N)
    (A : Block F a) (B : Block F b) (C : Block F c) (x y z : ℂ),
    IsAdmissibleGKModule A.gkRep →
    IsAdmissibleGKModule B.gkRep →
    IsAdmissibleGKModule C.gkRep →
    (∃ Q : InducedMap
      (orderedPairInducingBlocks (ha := ha) (hb := hb) (h := rfl) A B) ![x, y]
      (orderedPairInducingBlocks (ha := hb) (hb := ha) (h := Nat.add_comm b a) B A) ![y, x],
      Function.Surjective Q.1) →
    ∃ Q : InducedMap
      (B := prependInducingShape a ha (orderedPairInducingShape hb hc rfl) h)
      (B' := prependInducingShape b hb (orderedPairInducingShape ha hc rfl)
        ((Nat.add_left_comm b a c).trans h))
      (prependInducingBlocks A (orderedPairInducingBlocks B C)) (Fin.cons x ![y, z])
      (prependInducingBlocks B (orderedPairInducingBlocks A C)) (Fin.cons y ![x, z]),
      Function.Surjective Q.1

private theorem appendPairInducingData {a b c M N : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : a + b = M) (h : a + (b + c) = N)
    (A : Block F a) (B : Block F b) (C : Block F c) (x y z : ℂ) :
    let D := orderedPairInducingShape ha hb hab
    let L := appendInducingShape c hc D ((congrArg (· + c) hab).symm.trans ((Nat.add_assoc a b c).trans h))
    let R := prependInducingShape a ha (orderedPairInducingShape hb hc rfl) h
    let π : Blocks F L := appendInducingBlocks (orderedPairInducingBlocks A B) C
    let τ : Blocks F R := prependInducingBlocks A (orderedPairInducingBlocks B C)
    let s : Fin L.length → ℂ := Fin.snoc ![x, y] z
    let t : Fin R.length → ℂ := Fin.cons x ![y, z]
    L = R ∧ HEq π τ ∧ HEq s t := by
  intro D L R π τ s t
  have hData := inducingData_heq_of_labels (F := F)
    (π := π) (π' := τ) (s := s) (s' := t)
    (Equiv.refl (Fin 3)) (Equiv.refl (Fin 3)) (fun _ => rfl) ?_ ?_ ?_
  · exact ⟨eq_of_heq hData.2.1, hData.2.2⟩
  · intro i
    change Fin.snoc (α := fun _ => ℕ) D.size c i = R.size i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · erw [Fin.snoc_last]
      rfl
    · erw [Fin.snoc_castSucc]
      fin_cases j <;> rfl
  · intro i
    change HEq (appendInducingBlocks (orderedPairInducingBlocks A B) C i) (τ i)
    refine Fin.lastCases ?_ (fun j => ?_) i
    · erw [appendInducingBlocks, Fin.snoc_last]
      exact cast_heq _ _
    · erw [appendInducingBlocks, Fin.snoc_castSucc]
      refine (cast_heq _ _).trans ?_
      fin_cases j <;> rfl
  · intro i
    change Fin.snoc (α := fun _ => ℂ) ![x, y] z i = t i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]
      rfl
    · rw [Fin.snoc_castSucc]
      fin_cases j <;> rfl

set_option maxHeartbeats 2400000 in
private theorem pairSwapWithTerminalBlockFor (hApp : AppendInducedSurjectionFor F) :
    PairSwapWithTerminalBlockFor F := by
  intro a b c N ha hb hc h A B C x y z hA hB hC hSwap
  let D := orderedPairInducingShape ha hb (rfl : a + b = a + b)
  let D' := orderedPairInducingShape hb ha (Nat.add_comm b a)
  let π : Blocks F D := orderedPairInducingBlocks A B
  let π' : Blocks F D' := orderedPairInducingBlocks B A
  have hπ (i : Fin 2) : IsAdmissibleGKModule (π i).gkRep := by
    fin_cases i
    · exact hA
    · exact hB
  have hπ' (i : Fin 2) : IsAdmissibleGKModule (π' i).gkRep := by
    fin_cases i
    · exact hB
    · exact hA
  have hN := (Nat.add_assoc a b c).trans h
  have hLift := hApp (a + b) N c (Nat.add_pos_left ha b) hc hN
    D D' C z π π' ![x, y] ![y, x] hC hπ hπ' hSwap
  obtain ⟨hShape, hCoeffs, hParams⟩ := appendPairInducingData ha hb hc rfl h A B C x y z
  obtain ⟨hShape', hCoeffs', hParams'⟩ :=
    appendPairInducingData hb ha hc (Nat.add_comm b a) ((Nat.add_left_comm b a c).trans h) B A C y x z
  exact inducedSurjection_congr (F := F) (π := appendInducingBlocks π C)
    (τ := appendInducingBlocks π' C) (s := Fin.snoc ![x, y] z) (t := Fin.snoc ![y, x] z)
    hShape hCoeffs hParams hShape' hCoeffs' hParams' hLift

/-- The lift of a pair swap with a fixed terminal block holds over both archimedean fields. -/
def PairSwapWithTerminalBlockStatement : Prop :=
  PairSwapWithTerminalBlockFor ℝ ∧ PairSwapWithTerminalBlockFor ℂ

theorem pairSwapWithTerminalBlock : PairSwapWithTerminalBlockStatement :=
  ⟨pairSwapWithTerminalBlockFor appendInducedSurjection.1,
    pairSwapWithTerminalBlockFor appendInducedSurjection.2⟩

end Langlands.NormalizedIntertwining.Archimedean
