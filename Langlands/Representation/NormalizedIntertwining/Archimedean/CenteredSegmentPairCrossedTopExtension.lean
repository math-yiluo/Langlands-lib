import Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairTopExtension
import Langlands.Representation.NormalizedIntertwining.Archimedean.PairSwapWithTerminalBlock

/-! # Restoring the highest entry in the second segment -/

open scoped BigOperators

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric

private abbrev swapBlocks : Equiv.Perm (Fin 2) := Equiv.swap 0 1

open private pairLengths pairTailLengths pairRank pairTailRank pairTailRank_pos pairFullShape
  pairFusionRefinement pairFusionBlocks pairFusionOffsets topExponent restoreTopOrder
  prependTailFineData segmentTopFusionAtRank admissible_castBlock singletonZeroQuotient
  from Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairTopExtension

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F]

private abbrev partnerRank (n : Fin 2 → ℕ) (b : ℕ) := (b + 1) * (n 1 + 1)

private abbrev tailRank (n : Fin 2 → ℕ) (a : ℕ) := (a + 1) * (n 0 + 1)

private theorem partnerRank_pos (n : Fin 2 → ℕ) (b : ℕ) : 0 < partnerRank n b :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

private theorem tailRank_pos (n : Fin 2 → ℕ) (a : ℕ) : 0 < tailRank n a :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

private theorem swappedTailRank (n : Fin 2 → ℕ) (a b : ℕ) :
    partnerRank n b + tailRank n a = pairRank n (pairTailLengths a b) := by
  simp only [Fin.sum_univ_two]
  exact Nat.add_comm _ _

private theorem restoredRank (n : Fin 2 → ℕ) (a b : ℕ) :
    n 0 + 1 + (partnerRank n b + tailRank n a) = pairRank n (pairLengths a b) :=
  (congrArg (n 0 + 1 + ·) (swappedTailRank n a b)).trans (pairTailRank n a b)

private abbrev swappedTailShape (n : Fin 2 → ℕ) (a b : ℕ) :=
  orderedPairInducingShape (partnerRank_pos n b) (tailRank_pos n a) (swappedTailRank n a b)

private theorem swappedTailData (n : Fin 2 → ℕ) (a b : ℕ)
    (Jtail : Block F (tailRank n a)) (J : Blocks F (pairFullShape n a b)) (x : Fin 2 → ℂ) :
    let C := segmentBlockShape n (pairTailLengths a b)
    let C' := swappedTailShape n a b
    let π := permutedBlocks (B := C) swapBlocks (centeredSegmentPairTailBlocks n a b Jtail J)
    let τ : Blocks F C' := orderedPairInducingBlocks (J (1 : Fin 2)) Jtail
    let s := permutedParameter (B := C) swapBlocks (segmentTopTailCenters x)
    let t : Fin C'.length → ℂ := ![x 1, x 0 - 1 / 2]
    permutedShape C swapBlocks = C' ∧ HEq π τ ∧ HEq s t := by
  intro C C' π τ s t
  have h := inducingData_heq_of_labels (F := F)
    (π := π) (π' := τ) (s := s) (s' := t)
    (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2)) (fun _ => rfl) ?_ ?_ ?_
  · exact ⟨eq_of_heq h.2.1, h.2.2⟩
  · intro i
    fin_cases i <;> rfl
  · intro i
    fin_cases i <;> rfl
  · intro i
    fin_cases i <;> rfl

private abbrev swappedPairShape (n : Fin 2 → ℕ) (a b : ℕ) :=
  permutedShape (pairFullShape n a b) swapBlocks

private abbrev crossedFusionRefinement (n : Fin 2 → ℕ) (a b : ℕ) :
    BlockRefinement (swappedPairShape n a b) :=
  fun i => pairFusionRefinement n a b (swapBlocks⁻¹ i)

private abbrev crossedFusionBlocks (n : Fin 2 → ℕ) (a b : ℕ) (δ : Block F (n 0 + 1))
    (Jtail : Block F (tailRank n a)) (J : Blocks F (pairFullShape n a b)) :
    ∀ i, Blocks F (crossedFusionRefinement n a b i) :=
  fun i => pairFusionBlocks n a b δ Jtail J (swapBlocks⁻¹ i)

private abbrev crossedFusionOffsets (n : Fin 2 → ℕ) (a b : ℕ) :
    ∀ i, Fin (crossedFusionRefinement n a b i).length → ℂ :=
  fun i => pairFusionOffsets n a b (swapBlocks⁻¹ i)

private abbrev crossedFusionShape (n : Fin 2 → ℕ) (a b : ℕ) :=
  prependInducingShape (partnerRank n b) (partnerRank_pos n b)
    (orderedPairInducingShape (Nat.succ_pos (n 0)) (tailRank_pos n a) rfl)
    ((Nat.add_left_comm (partnerRank n b) (n 0 + 1) _).trans (restoredRank n a b))

set_option maxHeartbeats 2400000 in
private theorem crossedFusionFlattenedData (n : Fin 2 → ℕ) (a b : ℕ) (δ : Block F (n 0 + 1))
    (Jtail : Block F (tailRank n a)) (J : Blocks F (pairFullShape n a b)) (x : Fin 2 → ℂ) :
    let B := swappedPairShape n a b
    let R := crossedFusionRefinement n a b
    let y := permutedParameter (B := pairFullShape n a b) swapBlocks x
    let D := crossedFusionShape n a b
    let Γ' : Blocks F D := prependInducingBlocks (J (1 : Fin 2)) (orderedPairInducingBlocks δ Jtail)
    let v : Fin D.length → ℂ := Fin.cons (x 1) ![topExponent a x, x 0 - 1 / 2]
    B.flatten R = D ∧
      HEq (flattenedBlocks (B := B) (S := R) (crossedFusionBlocks n a b δ Jtail J)) Γ' ∧
      HEq (complexRefinedParameter B R (crossedFusionOffsets n a b) y) v := by
  intro B R y D Γ' v
  let e := B.flattenBlockEquiv R
  have hl : (B.flatten R).length = 3 := by
    change (∑ i : Fin 2, (R i).length) = 3
    rw [Fin.sum_univ_two]
    rfl
  let e' := e.trans (finCongr hl)
  let Γ := crossedFusionBlocks n a b δ Jtail J
  have he₀ : e' ⟨(0 : Fin 2), (0 : Fin 1)⟩ = 0 := by
    apply Fin.ext
    rfl
  have he₁ : e' ⟨(1 : Fin 2), (0 : Fin 2)⟩ = 1 := by
    apply Fin.ext
    rfl
  have he₂ : e' ⟨(1 : Fin 2), (1 : Fin 2)⟩ = 2 := by
    apply Fin.ext
    rfl
  have hdata (q : Σ i : Fin 2, Fin (R i).length) :
      (R q.1).size q.2 = D.size (e' q) ∧ HEq (Γ q.1 q.2) (Γ' (e' q)) ∧
        y q.1 + crossedFusionOffsets n a b q.1 q.2 = v (e' q) := by
    obtain ⟨i, j⟩ := q
    fin_cases i
    · change Fin 1 at j
      fin_cases j
      erw [he₀]
      exact ⟨rfl, HEq.rfl, add_zero _⟩
    · change Fin 2 at j
      fin_cases j
      · erw [he₁]
        exact ⟨Nat.one_mul _, cast_heq _ _, add_comm _ _⟩
      · erw [he₂]
        exact ⟨rfl, HEq.rfl, (sub_eq_add_neg _ _).symm⟩
  have h := inducingData_heq_of_labels (F := F)
    (π := flattenedBlocks (B := B) (S := R) Γ) (π' := Γ')
    (s := complexRefinedParameter B R (crossedFusionOffsets n a b) y) (s' := v)
    e e' (fun _ => rfl) ?_ ?_ ?_
  · exact ⟨eq_of_heq h.2.1, h.2.2⟩
  · intro q
    rw [B.flatten_size_flattenBlockEquiv]
    exact (hdata q).1
  · intro q
    change HEq (Γ (e.symm (e q)).1 (e.symm (e q)).2) (Γ' (e' q))
    rw [Equiv.symm_apply_apply]
    exact (hdata q).2.1
  · intro q
    change y (e.symm (e q)).1 + crossedFusionOffsets n a b (e.symm (e q)).1
      (e.symm (e q)).2 = v (e' q)
    rw [Equiv.symm_apply_apply]
    exact (hdata q).2.2

/-- Restore a maximal entry in the second induced segment using its
surjective swap with the first segment. The labels place the segment being
shortened first, and the coarse inductions use the swapped order. -/
def CenteredSegmentPairCrossedTopExtensionFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (n : Fin 2 → ℕ) (a b : ℕ) (δ : ∀ i, Block F (n i + 1))
    (Jtail : Block F (tailRank n a)) (J : Blocks F (pairFullShape n a b)) (x : Fin 2 → ℂ),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (δ i) t) →
    IsSegmentQuotient Jtail (δ 0) a (n 0).succ_pos rfl (-(a : ℝ) / 2) →
    (∀ i, IsSegmentQuotient (J i) (δ i) (pairLengths a b i) (n i).succ_pos rfl
      (-((pairLengths a b i : ℕ) : ℝ) / 2)) →
    (x 1).re + (b : ℝ) / 2 ≤ (x 0).re + ((a + 1 : ℕ) : ℝ) / 2 →
    (∃ Q : InducedMap
      (orderedPairInducingBlocks (ha := Nat.succ_pos (n 0)) (hb := partnerRank_pos n b)
        (h := rfl) (δ 0) (J (1 : Fin 2))) ![topExponent a x, x 1]
      (orderedPairInducingBlocks (ha := partnerRank_pos n b) (hb := Nat.succ_pos (n 0))
        (h := Nat.add_comm _ _) (J (1 : Fin 2)) (δ 0)) ![x 1, topExponent a x],
      Function.Surjective Q.1) →
    let k := pairLengths a b
    let k' := pairTailLengths a b
    let x' := segmentTopTailCenters x
    ∀ (q : Equiv.Perm (Fin (∑ i, (k' i + 1)))),
      Antitone (fun j => (segmentParameter k' x' (q j)).re) →
      (∃ Q : InducedMap (permutedBlocks (B := segmentShape n k') q⁻¹ (segmentBlocks k' δ))
          (permutedParameter (B := segmentShape n k') q⁻¹ (segmentParameter k' x'))
          (permutedBlocks (B := segmentBlockShape n k') swapBlocks
            (centeredSegmentPairTailBlocks n a b Jtail J))
          (permutedParameter (B := segmentBlockShape n k') swapBlocks x'),
        Function.Surjective Q.1) →
      ∀ (u : Equiv.Perm (Fin (∑ i, (k i + 1)))),
        Antitone (fun j => (segmentParameter k x (u j)).re) →
        ∃ Q : InducedMap (permutedBlocks (B := segmentShape n k) u⁻¹ (segmentBlocks k δ))
            (permutedParameter (B := segmentShape n k) u⁻¹ (segmentParameter k x))
            (permutedBlocks (B := pairFullShape n a b) swapBlocks J)
            (permutedParameter (B := pairFullShape n a b) swapBlocks x),
          Function.Surjective Q.1

set_option maxHeartbeats 5500000 in
private theorem centeredSegmentPairCrossedTopExtensionFor [MeasurableSpace F] {S : ParameterSystem F}
    (hTop : CenteredSegmentTopFusionFor F S) (hPre : PrependInducedSurjectionFor F)
    (hRefine : RefinementToBlockSurjectionsFor F) (hReorder : DecreasingDiscreteInductionReorderFor F S)
    (hLiftSwap : PairSwapWithTerminalBlockFor F) : CenteredSegmentPairCrossedTopExtensionFor F S := by
  intro n a b δ Jtail J x hδ htail hJ hmax hSwap k k' x' q hq hQ u hu
  let C := swappedTailShape n a b
  let τ : Blocks F C := orderedPairInducingBlocks (J (1 : Fin 2)) Jtail
  let t : Fin C.length → ℂ := ![x 1, x 0 - 1 / 2]
  let B := swappedPairShape n a b
  let R := crossedFusionRefinement n a b
  let Γ := crossedFusionBlocks n a b (δ 0) Jtail J
  let v := crossedFusionOffsets n a b
  let J' := permutedBlocks (B := pairFullShape n a b) swapBlocks J
  let y := permutedParameter (B := pairFullShape n a b) swapBlocks x
  let z := topExponent a x
  let w := restoreTopOrder a b q
  have hτ (i : Fin 2) : IsAdmissibleGKModule (τ i).gkRep := by
    fin_cases i
    · exact (hJ (1 : Fin 2)).1.2
    · exact htail.1.2
  have hΓ (i : Fin 2) : ∀ j, IsAdmissibleGKModule ((Γ i) j).gkRep := by
    fin_cases i
    · exact fun _ => (hJ (1 : Fin 2)).1.2
    · intro j
      change Fin 2 at j
      fin_cases j
      · exact admissible_castBlock (Nat.one_mul (n 0 + 1)).symm (hδ 0).1.2
      · exact htail.1.2
  have hInner (i : Fin 2) :
      ∃ T : HarishChandraPair.coefficientIntertwiners (inducedRep (Γ i) (v i))
        (inducedLie (Γ i) (v i)) (J' i).gkRep (J' i).gkLie, Function.Surjective T.1 := by
    fin_cases i
    · exact singletonZeroQuotient (J (1 : Fin 2)) (B.positive (0 : Fin 2)) (hJ (1 : Fin 2)).1
    · exact segmentTopFusionAtRank hTop (n 0) a rfl (δ 0) Jtail (J (0 : Fin 2))
        (hδ 0) htail (hJ (0 : Fin 2))
  obtain ⟨hShape, hCoeffs, hParams⟩ := crossedFusionFlattenedData n a b (δ 0) Jtail J x
  obtain ⟨T, hT⟩ : ∃ T : InducedMap
      (B := crossedFusionShape n a b)
      (prependInducingBlocks (J (1 : Fin 2)) (orderedPairInducingBlocks (δ 0) Jtail))
      (Fin.cons (x 1) ![z, x 0 - 1 / 2]) J' y, Function.Surjective T.1 := by
    have h := hRefine (pairRank n k) B R Γ v J' y hΓ hInner
    exact inducedSurjection_congr (F := F) (π := flattenedBlocks (B := B) (S := R) Γ)
      (s := complexRefinedParameter B R v y) (τ := J') (t := y)
      hShape hCoeffs hParams rfl HEq.rfl HEq.rfl h
  let D := permutedShape (segmentShape n k') q⁻¹
  let Δ := permutedBlocks (B := segmentShape n k') q⁻¹ (segmentBlocks k' δ)
  let s := permutedParameter (B := segmentShape n k') q⁻¹ (segmentParameter k' x')
  have hΔ (i : Fin D.length) : IsAdmissibleGKModule (Δ i).gkRep :=
    (hδ ((segmentPosition k').symm (q i)).1).1.2
  obtain ⟨hC, hτC, htC⟩ := swappedTailData n a b Jtail J x
  have hTail : ∃ Q : InducedMap Δ s τ t, Function.Surjective Q.1 :=
    inducedSurjection_congr (F := F) (π := Δ) (s := s)
      rfl HEq.rfl HEq.rfl hC hτC htC hQ
  obtain ⟨V, hV⟩ := hPre (pairRank n k') (pairRank n k) (n 0 + 1) (pairTailRank_pos n a b)
    (Nat.succ_pos _) (pairTailRank n a b) D C (δ 0) z Δ τ s t (hδ 0).1.2 hΔ hτ hTail
  obtain ⟨W, hW⟩ := hLiftSwap (n 0 + 1) (partnerRank n b) (tailRank n a) (pairRank n k)
    (Nat.succ_pos _) (partnerRank_pos n b) (tailRank_pos n a) (restoredRank n a b)
    (δ 0) (J (1 : Fin 2)) Jtail z (x 1) (x 0 - 1 / 2) (hδ 0).1.2 (hJ (1 : Fin 2)).1.2 htail.1.2 hSwap
  obtain ⟨hD, hΔD, hsD⟩ := prependTailFineData n a b δ x q
  obtain ⟨Q, hQ'⟩ : ∃ Q : InducedMap (permutedBlocks (B := segmentShape n k) w⁻¹ (segmentBlocks k δ))
      (permutedParameter (B := segmentShape n k) w⁻¹ (segmentParameter k x)) J' y,
      Function.Surjective Q.1 := by
    exact inducedSurjection_congr (F := F) (π := prependInducingBlocks (δ 0) Δ)
      (s := (Fin.cons z s : Fin (D.length + 1) → ℂ)) (τ := J') (t := y)
      hD hΔD hsD rfl HEq.rfl HEq.rfl
      ⟨HarishChandraPair.coefficientIntertwinersComp V (HarishChandraPair.coefficientIntertwinersComp W T),
        hT.comp (hW.comp hV)⟩
  have hw : Antitone (fun j => (segmentParameter k x (w j)).re) := by
    refine segmentTopTailOrder_antitone k x (Nat.succ_pos a) ?_ q hq
    intro i
    fin_cases i
    · exact le_rfl
    · exact hmax
  obtain ⟨U, hU⟩ := hReorder (pairRank n k) (segmentShape n k) (segmentBlocks k δ)
    (segmentParameter k x) u w (fun i => hδ ((segmentPosition k).symm i).1) hu hw
  exact ⟨HarishChandraPair.coefficientIntertwinersComp U Q, hQ'.comp hU.surjective⟩

/-- Crossed top restoration over both archimedean fields. -/
def CenteredSegmentPairCrossedTopExtensionStatement : Prop :=
  CenteredSegmentPairCrossedTopExtensionFor ℝ realParameterSystem ∧
    CenteredSegmentPairCrossedTopExtensionFor ℂ complexParameterSystem

theorem centeredSegmentPairCrossedTopExtension : CenteredSegmentPairCrossedTopExtensionStatement :=
  ⟨centeredSegmentPairCrossedTopExtensionFor centeredSegmentTopFusion.1
      prependInducedSurjection.1 refinementSurjections.1.1 decreasingDiscreteInductionReorder.1
      pairSwapWithTerminalBlock.1,
    centeredSegmentPairCrossedTopExtensionFor centeredSegmentTopFusion.2
      prependInducedSurjection.2 refinementSurjections.2.1 decreasingDiscreteInductionReorder.2
      pairSwapWithTerminalBlock.2⟩

end Langlands.NormalizedIntertwining.Archimedean
