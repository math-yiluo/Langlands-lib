import Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairBottomExtension
import Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairCrossedTopExtension

/-! # Restoring the lowest entry in the first induced segment -/

open scoped BigOperators

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.Geometric
open private pairLengths pairTailLengths pairFullShape pairRank from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairTopExtension
open private partnerRank tailRank partnerRank_pos tailRank_pos from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairCrossedTopExtension
open private pairHeadRank bottomExponent pairBottomRefinement pairBottomBlocks pairBottomOffsets
  flattenedData_of_labels bottomPairAppendShape bottomFusionPairOfOrder appendBottomPairQuotient from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairBottomExtension

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F]

private theorem bottomCrossRank (n : Fin 2 → ℕ) (a b : ℕ) :
    tailRank n a + (partnerRank n b + (n 0 + 1)) = pairRank n (pairLengths a b) := by
  rw [← Nat.add_assoc]
  exact pairHeadRank n a b

private abbrev beforeCrossShape (n : Fin 2 → ℕ) (a b : ℕ) :=
  prependInducingShape (tailRank n a) (tailRank_pos n a)
    (orderedPairInducingShape (partnerRank_pos n b) (Nat.succ_pos (n 0)) rfl) (bottomCrossRank n a b)

private abbrev afterCrossShape (n : Fin 2 → ℕ) (a b : ℕ) :=
  prependInducingShape (tailRank n a) (tailRank_pos n a)
    (orderedPairInducingShape (Nat.succ_pos (n 0)) (partnerRank_pos n b) (Nat.add_comm _ _))
    (bottomCrossRank n a b)

set_option maxHeartbeats 1300000 in
private theorem beforeCrossData (n : Fin 2 → ℕ) (a b : ℕ) (δ : Block F (n 0 + 1))
    (Jhead : Block F (tailRank n a)) (J : Blocks F (pairFullShape n a b)) (x : Fin 2 → ℂ) :
    let C := bottomPairAppendShape n a b 1
    let D := beforeCrossShape n a b
    let τ : Blocks F C := appendInducingBlocks (centeredSegmentPairTailBlocks n a b Jhead J) δ
    let τ' : Blocks F D := prependInducingBlocks Jhead (orderedPairInducingBlocks (J (1 : Fin 2)) δ)
    let s : Fin C.length → ℂ := Fin.snoc (segmentBottomHeadCenters x) (bottomExponent a x)
    let s' : Fin D.length → ℂ := Fin.cons (x 0 + 1 / 2) ![x 1, bottomExponent a x]
    C = D ∧ HEq τ τ' ∧ HEq s s' := by
  intro C D τ τ' s s'
  have h := inducingData_heq_of_labels (F := F)
    (π := τ) (π' := τ') (s := s) (s' := s')
    (Equiv.refl (Fin 3)) (Equiv.refl (Fin 3)) (fun _ => rfl) ?_ ?_ ?_
  · exact ⟨eq_of_heq h.2.1, h.2.2⟩
  · intro i
    fin_cases i <;> rfl
  · intro i
    fin_cases i <;> rfl
  · intro i
    fin_cases i <;> rfl

set_option maxHeartbeats 1600000 in
private theorem afterCrossData (n : Fin 2 → ℕ) (a b : ℕ) (δ : Block F (n 0 + 1))
    (Jhead : Block F (tailRank n a)) (J : Blocks F (pairFullShape n a b)) (x : Fin 2 → ℂ) :
    let B := pairFullShape n a b
    let R := pairBottomRefinement n a b
    let Γ := pairBottomBlocks n a b δ Jhead J
    let v := pairBottomOffsets n a b
    let D := afterCrossShape n a b
    let Γ' : Blocks F D := prependInducingBlocks Jhead (orderedPairInducingBlocks δ (J (1 : Fin 2)))
    let t : Fin D.length → ℂ := Fin.cons (x 0 + 1 / 2) ![bottomExponent a x, x 1]
    B.flatten R = D ∧ HEq (flattenedBlocks (B := B) (S := R) Γ) Γ' ∧
      HEq (complexRefinedParameter B R v x) t := by
  intro B R Γ v D Γ' t
  let hl : (B.flatten R).length = D.length := by
    change (∑ i : Fin 2, (R i).length) = 3
    rw [Fin.sum_univ_two]
    rfl
  let e : (Σ i : Fin 2, Fin (R i).length) ≃ Fin 3 :=
    (B.flattenBlockEquiv R).trans (finCongr hl)
  have he₀ : e ⟨(0 : Fin 2), (0 : Fin 2)⟩ = 0 := Fin.ext rfl
  have he₁ : e ⟨(0 : Fin 2), (1 : Fin 2)⟩ = 1 := Fin.ext rfl
  have he₂ : e ⟨(1 : Fin 2), (0 : Fin 1)⟩ = 2 := Fin.ext rfl
  apply flattenedData_of_labels B D R Γ v x Γ' t hl
  intro q
  change (R q.1).size q.2 = D.size (e q) ∧
    HEq (Γ q.1 q.2) (Γ' (e q)) ∧ x q.1 + v q.1 q.2 = t (e q)
  obtain ⟨i, j⟩ := q
  fin_cases i
  · change Fin 2 at j
    fin_cases j
    · erw [he₀]
      exact ⟨rfl, HEq.rfl, rfl⟩
    · erw [he₁]
      exact ⟨Nat.one_mul _, cast_heq _ _, add_comm _ _⟩
  · change Fin 1 at j
    fin_cases j
    erw [he₂]
    exact ⟨rfl, HEq.rfl, add_zero _⟩

/-- Restore a minimal exponent in the first induced segment. The deleted
entry must have a surjective swap with the intact segment, moving to its left. -/
def CenteredSegmentPairCrossedBottomExtensionFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (n : Fin 2 → ℕ) (a b : ℕ) (δ : ∀ i, Block F (n i + 1))
    (Jhead : Block F (tailRank n a)) (J : Blocks F (pairFullShape n a b)) (x : Fin 2 → ℂ),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (δ i) t) →
    IsSegmentQuotient Jhead (δ 0) a (n 0).succ_pos rfl (-(a : ℝ) / 2) →
    (∀ i, IsSegmentQuotient (J i) (δ i) (pairLengths a b i) (n i).succ_pos rfl
      (-((pairLengths a b i : ℕ) : ℝ) / 2)) →
    (x 0).re - ((a + 1 : ℕ) : ℝ) / 2 ≤ (x 1).re - (b : ℝ) / 2 →
    (∃ Q : InducedMap
      (orderedPairInducingBlocks (ha := partnerRank_pos n b) (hb := Nat.succ_pos (n 0))
        (h := rfl) (J (1 : Fin 2)) (δ 0)) ![x 1, bottomExponent a x]
      (orderedPairInducingBlocks (ha := Nat.succ_pos (n 0)) (hb := partnerRank_pos n b)
        (h := Nat.add_comm _ _) (δ 0) (J (1 : Fin 2))) ![bottomExponent a x, x 1],
      Function.Surjective Q.1) →
    let k := pairLengths a b
    let k' := pairTailLengths a b
    let x' := segmentBottomHeadCenters x
    ∀ (q : Equiv.Perm (Fin (∑ i, (k' i + 1)))),
      Antitone (fun j => (segmentParameter k' x' (q j)).re) →
      (∃ Q : InducedMap (permutedBlocks (B := segmentShape n k') q⁻¹ (segmentBlocks k' δ))
          (permutedParameter (B := segmentShape n k') q⁻¹ (segmentParameter k' x'))
          (centeredSegmentPairTailBlocks n a b Jhead J) x',
        Function.Surjective Q.1) →
      ∀ (u : Equiv.Perm (Fin (∑ i, (k i + 1)))),
        Antitone (fun j => (segmentParameter k x (u j)).re) →
        ∃ Q : InducedMap (permutedBlocks (B := segmentShape n k) u⁻¹ (segmentBlocks k δ))
            (permutedParameter (B := segmentShape n k) u⁻¹ (segmentParameter k x)) J x,
          Function.Surjective Q.1

set_option maxHeartbeats 3500000 in
private theorem bottomPairSwap (hPre : PrependInducedSurjectionFor F)
    (n : Fin 2 → ℕ) (a b : ℕ) (δ : Block F (n 0 + 1))
    (Jhead : Block F (tailRank n a)) (J : Blocks F (pairFullShape n a b)) (x : Fin 2 → ℂ)
    (hδ : IsAdmissibleGKModule δ.gkRep) (hhead : IsAdmissibleGKModule Jhead.gkRep)
    (hJ : IsAdmissibleGKModule (J (1 : Fin 2)).gkRep)
    (hSwap : ∃ Q : InducedMap
      (orderedPairInducingBlocks (ha := partnerRank_pos n b) (hb := Nat.succ_pos (n 0))
        (h := rfl) (J (1 : Fin 2)) δ) ![x 1, bottomExponent a x]
      (orderedPairInducingBlocks (ha := Nat.succ_pos (n 0)) (hb := partnerRank_pos n b)
        (h := Nat.add_comm _ _) δ (J (1 : Fin 2))) ![bottomExponent a x, x 1],
      Function.Surjective Q.1) :
    let C := bottomPairAppendShape n a b 1
    let D := afterCrossShape n a b
    let τ : Blocks F C := appendInducingBlocks (centeredSegmentPairTailBlocks n a b Jhead J) δ
    let τ' : Blocks F D := prependInducingBlocks Jhead (orderedPairInducingBlocks δ (J (1 : Fin 2)))
    let s : Fin C.length → ℂ := Fin.snoc (segmentBottomHeadCenters x) (bottomExponent a x)
    let s' : Fin D.length → ℂ := Fin.cons (x 0 + 1 / 2) ![bottomExponent a x, x 1]
    ∃ V : InducedMap τ s τ' s', Function.Surjective V.1 := by
  intro C D τ τ' s s'
  let E := orderedPairInducingShape (partnerRank_pos n b) (Nat.succ_pos (n 0)) rfl
  let E' := orderedPairInducingShape (Nat.succ_pos (n 0)) (partnerRank_pos n b) (Nat.add_comm _ _)
  let π : Blocks F E := orderedPairInducingBlocks (J (1 : Fin 2)) δ
  let π' : Blocks F E' := orderedPairInducingBlocks δ (J (1 : Fin 2))
  let p : Fin 2 → ℂ := ![x 1, bottomExponent a x]
  let p' : Fin 2 → ℂ := ![bottomExponent a x, x 1]
  have hπ (i : Fin 2) : IsAdmissibleGKModule (π i).gkRep := by
    fin_cases i
    · exact hJ
    · exact hδ
  have hπ' (i : Fin 2) : IsAdmissibleGKModule (π' i).gkRep := by
    fin_cases i
    · exact hδ
    · exact hJ
  have hV := hPre (partnerRank n b + (n 0 + 1)) (pairRank n (pairLengths a b)) (tailRank n a)
    (Nat.add_pos_left (partnerRank_pos n b) _) (tailRank_pos n a) (bottomCrossRank n a b) E E'
    Jhead (x 0 + 1 / 2) π π' p p' hhead hπ hπ' hSwap
  obtain ⟨hC, hτ, hs⟩ := beforeCrossData n a b δ Jhead J x
  exact inducedSurjection_congr (F := F)
    (π := prependInducingBlocks (hd := tailRank_pos n a) (hM := bottomCrossRank n a b) Jhead π)
    (s := (Fin.cons (x 0 + 1 / 2) p : Fin 3 → ℂ)) (τ := τ') (t := s')
    hC.symm hτ.symm hs.symm rfl HEq.rfl HEq.rfl hV

set_option maxHeartbeats 5000000 in
private theorem centeredSegmentPairCrossedBottomExtensionFor [MeasurableSpace F] {S : ParameterSystem F}
    (hBottom : CenteredSegmentBottomFusionFor F S) (hApp : AppendInducedSurjectionFor F)
    (hPre : PrependInducedSurjectionFor F) (hRefine : RefinementToBlockSurjectionsFor F)
    (hReorder : DecreasingDiscreteInductionReorderFor F S) :
    CenteredSegmentPairCrossedBottomExtensionFor F S := by
  intro n a b δ Jhead J x hδ hhead hJ hmin hSwap k k' x' q hq hQ u hu
  let B := pairFullShape n a b
  let R := pairBottomRefinement n a b
  let Γ := pairBottomBlocks n a b (δ 0) Jhead J
  let v := pairBottomOffsets n a b
  let D := afterCrossShape n a b
  let τ' : Blocks F D := prependInducingBlocks Jhead (orderedPairInducingBlocks (δ 0) (J (1 : Fin 2)))
  let t : Fin D.length → ℂ := Fin.cons (x 0 + 1 / 2) ![bottomExponent a x, x 1]
  obtain ⟨hShape, hCoeffs, hParams⟩ := afterCrossData n a b (δ 0) Jhead J x
  obtain ⟨T, hT⟩ : ∃ T : InducedMap τ' t J x, Function.Surjective T.1 := by
    exact inducedSurjection_congr (F := F) (π := flattenedBlocks (B := B) (S := R) Γ)
      (s := complexRefinedParameter B R v x) (τ := J) (t := x)
      hShape hCoeffs hParams rfl HEq.rfl HEq.rfl
      (bottomFusionPairOfOrder hBottom hRefine n a b δ Jhead J x 1 hδ hhead hJ)
  obtain ⟨V, hV⟩ := bottomPairSwap hPre n a b (δ 0) Jhead J x
    (hδ 0).1.2 hhead.1.2 (hJ (1 : Fin 2)).1.2 hSwap
  obtain ⟨Q, hQ'⟩ := appendBottomPairQuotient hApp hReorder n a b δ Jhead J x 1
    hδ hhead.1.2 (hJ (1 : Fin 2)).1.2 hmin q hq hQ u hu
  let A := bottomPairAppendShape n a b 1
  let τ : Blocks F A := appendInducingBlocks (centeredSegmentPairTailBlocks n a b Jhead J) (δ 0)
  let s : Fin A.length → ℂ := Fin.snoc x' (bottomExponent a x)
  let π := permutedBlocks (B := segmentShape n k) u⁻¹ (segmentBlocks k δ)
  let p := permutedParameter (B := segmentShape n k) u⁻¹ (segmentParameter k x)
  let W : InducedMap π p τ' t := HarishChandraPair.coefficientIntertwinersComp
    (ρV := inducedRep π p) (πV := inducedLie π p) (ρW := inducedRep τ s) (πW := inducedLie τ s)
    (ρX := inducedRep τ' t) (πX := inducedLie τ' t) Q V
  exact ⟨HarishChandraPair.coefficientIntertwinersComp W T, hT.comp (hV.comp hQ')⟩

/-- The crossed lowest-entry extension over both archimedean fields. -/
def CenteredSegmentPairCrossedBottomExtensionStatement : Prop :=
  CenteredSegmentPairCrossedBottomExtensionFor ℝ realParameterSystem ∧
    CenteredSegmentPairCrossedBottomExtensionFor ℂ complexParameterSystem

theorem centeredSegmentPairCrossedBottomExtension : CenteredSegmentPairCrossedBottomExtensionStatement :=
  ⟨centeredSegmentPairCrossedBottomExtensionFor centeredSegmentBottomFusion.1
      appendInducedSurjection.1 prependInducedSurjection.1 refinementSurjections.1.1
      decreasingDiscreteInductionReorder.1,
    centeredSegmentPairCrossedBottomExtensionFor centeredSegmentBottomFusion.2
      appendInducedSurjection.2 prependInducedSurjection.2 refinementSurjections.2.1
      decreasingDiscreteInductionReorder.2⟩

end Langlands.NormalizedIntertwining.Archimedean
