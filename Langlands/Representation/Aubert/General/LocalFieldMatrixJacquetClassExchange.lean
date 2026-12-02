import Langlands.Representation.Aubert.General.LocalFieldMatrixQuasicuspidalJacquetExchangeProof

/-! Comparing the reversed Aubert Jacquet class with an actual target object. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.Aubert.General.RationalPointFamily.GL

open GeneralLinear Geometric CuspidalSupport SmoothRep
open SmoothRep.FiniteLengthGrothendieckGroup

universe u v

/-- An equivariant comparison with the transported reversed Jacquet module
identifies the full signed class after Jacquet restriction. -/
theorem localFieldMatrixJacquet_signed_eq_of_equiv
    {F : Type u} [Field F] (T : LocalFieldData F) {n : ℕ} (hn : 0 < n)
    (h : LocalFieldMatrixParabolicExactLength.{u,v} T n) (C : BlockShape n) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ (A B : SmoothRep.{0,u,max (u + 1) v} ℂ (GeneralLinear n F))
      (hA : A.HasFiniteLength) (hB : B.HasFiniteLength),
      let J := (T.normalizedJacquetFunctor C.reverse).obj A
      let hw := conjugatesLevi_reversePermutation F C
      let Y := (T.normalizedJacquetFunctor C).obj B
      IsLeviQuasicuspidal C.reverse J.representation →
      Nonempty ((transport C.reverse C C.reversePermutation hw J.representation).Equiv
        Y.representation) →
      let j := map (T.normalizedJacquetFunctor C) (h C).2.2.1 (h C).2.2.2
      j (localFieldMatrixAlternatingOperator T n h (ofRepresentation A hA)) =
        j ((-1 : ℤ) ^ (n - C.length) • ofRepresentation B hB) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro A B hA hB J hw Y hqc hEq j
  obtain ⟨e⟩ := hEq
  let X := (transportFunctor C.reverse C C.reversePermutation hw).obj J
  let hX := transportFunctor_preservesFiniteLength F C.reverse C C.reversePermutation hw J
    ((h C.reverse).2.2.1 A hA)
  let hY := (h C).2.2.1 B hB
  have he : ofRepresentation X hX = ofRepresentation Y hY :=
    ofRepresentation_eq_of_equiv hX hY e
  have hj : j (ofRepresentation B hB) = ofRepresentation Y hY :=
    map_ofRepresentation _ _ _ B hB
  have hExchange := localFieldMatrixQuasicuspidalJacquetExchange.{u,v}
    F T n hn h C A hA hqc
  change j (localFieldMatrixAlternatingOperator T n h (ofRepresentation A hA)) =
    (-1 : ℤ) ^ (n - C.length) • ofRepresentation X hX at hExchange
  rw [hExchange, he, map_smul, hj]

end Langlands.Aubert.General.RationalPointFamily.GL
