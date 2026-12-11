import Langlands.Representation.NormalizedIntertwining.Archimedean.AppendInducedSurjection
import Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentBottomFusion
import Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentBottomHead
import Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairTopExtension

/-! # Restoring the lowest entry in the second induced segment -/

open scoped BigOperators

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.Geometric
open private segmentParameter_position from
  Langlands.Representation.NormalizedIntertwining.SegmentDiagramRegularLocus
open private pairLengths pairTailLengths pairFullShape pairRank pairTailRank pairTailRank_pos
  admissible_castBlock singletonZeroQuotient from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairTopExtension
open private bottomFusionRank from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentBottomFusion

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F]

private abbrev swapPair : Equiv.Perm (Fin 2) := Equiv.swap 0 1

private theorem pairHeadRank (n : Fin 2 → ℕ) (a b : ℕ) :
    pairRank n (pairTailLengths a b) + (n 0 + 1) = pairRank n (pairLengths a b) :=
  (Nat.add_comm _ _).trans (pairTailRank n a b)

private abbrev bottomExponent (a : ℕ) (x : Fin 2 → ℂ) : ℂ :=
  (↑(-(((a + 1 : ℕ) : ℝ) / 2)) : ℂ) + x 0

private abbrev restoreBottomOrder (a b : ℕ)
    (q : Equiv.Perm (Fin (∑ i, (pairTailLengths a b i + 1)))) :=
  segmentBottomHeadOrder (pairLengths a b) (Nat.succ_pos a) q

set_option maxHeartbeats 3200000 in
private theorem appendHeadFineData (n : Fin 2 → ℕ) (a b : ℕ) (δ : ∀ i, Block F (n i + 1))
    (x : Fin 2 → ℂ) (q : Equiv.Perm (Fin (∑ i, (pairTailLengths a b i + 1)))) :
    let k := pairLengths a b
    let k' := pairTailLengths a b
    let C := permutedShape (segmentShape n k') q⁻¹
    let D := permutedShape (segmentShape n k) (restoreBottomOrder a b q)⁻¹
    let τ := permutedBlocks (B := segmentShape n k') q⁻¹ (segmentBlocks k' δ)
    let t := permutedParameter (B := segmentShape n k') q⁻¹
      (segmentParameter k' (segmentBottomHeadCenters x))
    let B := appendInducingShape (n 0 + 1) (Nat.succ_pos _) C (pairHeadRank n a b)
    B = D ∧
      HEq (appendInducingBlocks (hd := Nat.succ_pos _) (hM := pairHeadRank n a b) τ (δ 0))
        (permutedBlocks (B := segmentShape n k) (restoreBottomOrder a b q)⁻¹ (segmentBlocks k δ)) ∧
      HEq (Fin.snoc t (bottomExponent a x) : Fin (C.length + 1) → ℂ)
        (permutedParameter (B := segmentShape n k) (restoreBottomOrder a b q)⁻¹ (segmentParameter k x)) := by
  intro k k' C D τ t B
  let e := segmentTopTailIndex k (Nat.succ_pos a)
  let u := restoreBottomOrder a b q
  let Γ := appendInducingBlocks (hd := Nat.succ_pos _) (hM := pairHeadRank n a b) τ (δ 0)
  let v : Fin B.length → ℂ := Fin.snoc t (bottomExponent a x)
  let Γ' := permutedBlocks (B := segmentShape n k) u⁻¹ (segmentBlocks k δ)
  let v' := permutedParameter (B := segmentShape n k) u⁻¹ (segmentParameter k x)
  have hdata (i : Fin B.length) : B.size i = D.size (e i) ∧
      HEq (Γ i) (Γ' (e i)) ∧ v i = v' (e i) := by
    refine Fin.lastCases ?_ ?_ i
    · have hpos : u (e (Fin.last _)) = segmentPosition k ⟨0, Fin.last _⟩ :=
        segmentBottomHeadOrder_last k (Nat.succ_pos a) q
      have ho : ((segmentPosition k).symm (u (e (Fin.last _)))).1 = 0 := by
        rw [hpos, Equiv.symm_apply_apply]
      refine ⟨?_, ?_, ?_⟩
      · change Fin.snoc (α := fun _ => ℕ) C.size (n 0 + 1) (Fin.last _) =
          n ((segmentPosition k).symm (u (e (Fin.last _)))).1 + 1
        rw [Fin.snoc_last, ho]
      · change HEq (Γ (Fin.last _)) (δ ((segmentPosition k).symm (u (e (Fin.last _)))).1)
        rw [ho]
        unfold Γ appendInducingBlocks
        rw [Fin.snoc_last]
        exact cast_heq _ _
      · change Fin.snoc (α := fun _ => ℂ) t (bottomExponent a x) (Fin.last _) =
          segmentParameter k x (u (e (Fin.last _)))
        rw [Fin.snoc_last, hpos, segmentParameter_position]
        simp [bottomExponent, k]
        ring
    · intro j
      have hp : u (e j.castSucc) = segmentBottomHeadEntry k (Nat.succ_pos a) (q j) :=
        segmentBottomHeadOrder_castSucc k (Nat.succ_pos a) q j
      obtain ⟨ho, hz⟩ := segmentBottomHead_data k x (Nat.succ_pos a) (q j)
      refine ⟨?_, ?_, ?_⟩
      · change Fin.snoc (α := fun _ => ℕ) C.size (n 0 + 1) j.castSucc =
          n ((segmentPosition k).symm (u (e j.castSucc))).1 + 1
        rw [Fin.snoc_castSucc, hp, ho]
        rfl
      · change HEq (Γ j.castSucc) (δ ((segmentPosition k).symm (u (e j.castSucc))).1)
        rw [hp, ho]
        unfold Γ appendInducingBlocks
        rw [Fin.snoc_castSucc]
        exact cast_heq _ _
      · change Fin.snoc (α := fun _ => ℂ) t (bottomExponent a x) j.castSucc =
          segmentParameter k x (u (e j.castSucc))
        rw [Fin.snoc_castSucc, hp, hz]
        rfl
  have h := inducingData_heq_of_labels (F := F) (π := Γ) (π' := Γ') (s := v) (s' := v')
    (Equiv.refl (Fin B.length)) e (fun _ => rfl)
    (fun i => (hdata i).1) (fun i => (hdata i).2.1) (fun i => (hdata i).2.2)
  exact ⟨eq_of_heq h.2.1, h.2.2⟩

private def bottomFusionShapeAt (n a : ℕ) {r : ℕ}
    (h : ∑ i, (segmentBottomFusionShape n a).size i = r) : BlockShape r where
  length := (segmentBottomFusionShape n a).length
  size := (segmentBottomFusionShape n a).size
  positive := (segmentBottomFusionShape n a).positive
  sum_eq := h

private def pairBottomRefinement (n : Fin 2 → ℕ) (a b : ℕ) : BlockRefinement (pairFullShape n a b) :=
  Fin.cases (motive := fun i : Fin 2 => BlockShape ((pairFullShape n a b).size i))
    (bottomFusionShapeAt (n 0) a (bottomFusionRank (n 0) a).symm)
    (fun i => repeatedShape 0 ((pairFullShape n a b).size i.succ)
      ((pairFullShape n a b).positive i.succ) (Nat.one_mul _))

private def pairBottomBlocks (n : Fin 2 → ℕ) (a b : ℕ) (δ : Block F (n 0 + 1))
    (Jhead : Block F ((a + 1) * (n 0 + 1))) (J : Blocks F (pairFullShape n a b)) :
    ∀ i, Blocks F (pairBottomRefinement n a b i) :=
  Fin.cases (motive := fun i : Fin 2 => Blocks F (pairBottomRefinement n a b i))
    (segmentBottomFusionBlocks Jhead δ) (fun i _ => J i.succ)

private def pairBottomOffsets (n : Fin 2 → ℕ) (a b : ℕ) :
    ∀ i, Fin (pairBottomRefinement n a b i).length → ℂ :=
  Fin.cases (motive := fun i : Fin 2 => Fin (pairBottomRefinement n a b i).length → ℂ)
    (segmentBottomFusionParameter a) (fun _ _ => 0)

private theorem flattenedData_of_labels {N : ℕ} (B D : BlockShape N) (R : BlockRefinement B)
    (Γ : ∀ i, Blocks F (R i)) (v : ∀ i, Fin (R i).length → ℂ) (x : Fin B.length → ℂ)
    (Γ' : Blocks F D) (t : Fin D.length → ℂ) (hl : (B.flatten R).length = D.length)
    (hdata : ∀ q : Σ i : Fin B.length, Fin (R i).length,
      let j := Fin.cast hl (B.flattenBlockEquiv R q)
      (R q.1).size q.2 = D.size j ∧ HEq (Γ q.1 q.2) (Γ' j) ∧ x q.1 + v q.1 q.2 = t j) :
    B.flatten R = D ∧ HEq (flattenedBlocks (B := B) (S := R) Γ) Γ' ∧
      HEq (complexRefinedParameter B R v x) t := by
  let e := B.flattenBlockEquiv R
  let e' := e.trans (finCongr hl)
  have h := inducingData_heq_of_labels (F := F)
    (π := flattenedBlocks (B := B) (S := R) Γ) (π' := Γ')
    (s := complexRefinedParameter B R v x) (s' := t)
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
    change x (e.symm (e q)).1 + v (e.symm (e q)).1 (e.symm (e q)).2 = t (e' q)
    rw [Equiv.symm_apply_apply]
    exact (hdata q).2.2

private abbrev bottomPairAppendShape (n : Fin 2 → ℕ) (a b : ℕ) (ρ : Equiv.Perm (Fin 2)) :=
  appendInducingShape (n 0 + 1) (Nat.succ_pos _)
    (permutedShape (segmentBlockShape n (pairTailLengths a b)) ρ) (pairHeadRank n a b)

set_option maxHeartbeats 2400000 in
private theorem bottomFusionFlattenedData (n : Fin 2 → ℕ) (a b : ℕ) (δ : Block F (n 0 + 1))
    (Jhead : Block F ((a + 1) * (n 0 + 1))) (J : Blocks F (pairFullShape n a b)) (x : Fin 2 → ℂ) :
    let B := permutedShape (pairFullShape n a b) swapPair
    let R : BlockRefinement B := fun i => pairBottomRefinement n a b (swapPair⁻¹ i)
    let Γ : ∀ i, Blocks F (R i) := fun i => pairBottomBlocks n a b δ Jhead J (swapPair⁻¹ i)
    let v : ∀ i, Fin (R i).length → ℂ := fun i => pairBottomOffsets n a b (swapPair⁻¹ i)
    let y := permutedParameter (B := pairFullShape n a b) swapPair x
    let C := segmentBlockShape n (pairTailLengths a b)
    let τ := permutedBlocks (B := C) swapPair (centeredSegmentPairTailBlocks n a b Jhead J)
    let s := permutedParameter (B := C) swapPair (segmentBottomHeadCenters x)
    let D := bottomPairAppendShape n a b swapPair
    B.flatten R = D ∧
      HEq (flattenedBlocks (B := B) (S := R) Γ)
        (appendInducingBlocks (hd := Nat.succ_pos _) (hM := pairHeadRank n a b) τ δ) ∧
      HEq (complexRefinedParameter B R v y) (Fin.snoc s (bottomExponent a x) : Fin 3 → ℂ) := by
  intro B R Γ v y C τ s D
  let hl : (B.flatten R).length = D.length := by
    change (∑ i : Fin 2, (R i).length) = 3
    rw [Fin.sum_univ_two]
    rfl
  let e : (Σ i : Fin 2, Fin (R i).length) ≃ Fin 3 :=
    (B.flattenBlockEquiv R).trans (finCongr hl)
  let Γ' : Blocks F D := appendInducingBlocks τ δ
  let t : Fin D.length → ℂ := Fin.snoc s (bottomExponent a x)
  have he₀ : e ⟨(0 : Fin 2), (0 : Fin 1)⟩ = 0 := Fin.ext rfl
  have he₁ : e ⟨(1 : Fin 2), (0 : Fin 2)⟩ = 1 := Fin.ext rfl
  have he₂ : e ⟨(1 : Fin 2), (1 : Fin 2)⟩ = 2 := Fin.ext rfl
  apply flattenedData_of_labels B D R Γ v y Γ' t hl
  intro q
  change (R q.1).size q.2 = D.size (e q) ∧
    HEq (Γ q.1 q.2) (Γ' (e q)) ∧ y q.1 + v q.1 q.2 = t (e q)
  obtain ⟨i, j⟩ := q
  fin_cases i
  · change Fin 1 at j
    fin_cases j
    erw [he₀]
    exact ⟨rfl, HEq.rfl, add_zero _⟩
  · change Fin 2 at j
    fin_cases j
    · erw [he₁]
      exact ⟨rfl, HEq.rfl, rfl⟩
    · erw [he₂]
      exact ⟨Nat.one_mul _, cast_heq _ _, add_comm _ _⟩

section

variable [MeasurableSpace F] {S : ParameterSystem F}

private theorem segmentBottomFusionAtRank (hBottom : CenteredSegmentBottomFusionFor F S)
    (n a : ℕ) {r : ℕ} (h : (a + 1 + 1) * (n + 1) = r)
    (δ : Block F (n + 1)) (Jhead : Block F ((a + 1) * (n + 1))) (J : Block F r)
    (hδ : δ.IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S δ x)
    (hhead : IsSegmentQuotient Jhead δ a n.succ_pos rfl (-(a : ℝ) / 2))
    (hJ : IsSegmentQuotient J δ (a + 1) n.succ_pos h (-((a + 1 : ℕ) : ℝ) / 2)) :
    let B := bottomFusionShapeAt n a ((bottomFusionRank n a).symm.trans h)
    let Γ : Blocks F B := segmentBottomFusionBlocks Jhead δ
    let v := segmentBottomFusionParameter a
    ∃ Q : HarishChandraPair.coefficientIntertwiners (inducedRep Γ v) (inducedLie Γ v) J.gkRep J.gkLie,
      Function.Surjective Q.1 := by
  have hr := (bottomFusionRank n a).symm.trans h
  cases hr
  exact hBottom n a δ Jhead J hδ hhead hJ

set_option maxHeartbeats 3600000 in
private theorem bottomFusionPairOfOrder (hBottom : CenteredSegmentBottomFusionFor F S)
    (hRefine : RefinementToBlockSurjectionsFor F)
    (n : Fin 2 → ℕ) (a b : ℕ) (δ : ∀ i, Block F (n i + 1))
    (Jhead : Block F ((a + 1) * (n 0 + 1))) (J : Blocks F (pairFullShape n a b))
    (x : Fin 2 → ℂ) (ρ : Equiv.Perm (Fin 2))
    (hδ : ∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (δ i) t)
    (hhead : IsSegmentQuotient Jhead (δ 0) a (n 0).succ_pos rfl (-(a : ℝ) / 2))
    (hJ : ∀ i, IsSegmentQuotient (J i) (δ i) (pairLengths a b i) (n i).succ_pos rfl
      (-((pairLengths a b i : ℕ) : ℝ) / 2)) :
    let B := permutedShape (pairFullShape n a b) ρ
    let R : BlockRefinement B := fun i => pairBottomRefinement n a b (ρ⁻¹ i)
    let Γ : ∀ i, Blocks F (R i) := fun i => pairBottomBlocks n a b (δ 0) Jhead J (ρ⁻¹ i)
    let v : ∀ i, Fin (R i).length → ℂ := fun i => pairBottomOffsets n a b (ρ⁻¹ i)
    let y := permutedParameter (B := pairFullShape n a b) ρ x
    let J' := permutedBlocks (B := pairFullShape n a b) ρ J
    ∃ T : InducedMap (flattenedBlocks (B := B) (S := R) Γ)
      (complexRefinedParameter B R v y) J' y, Function.Surjective T.1 := by
  intro B R Γ v y J'
  let A := pairFullShape n a b
  let Δ := pairBottomBlocks n a b (δ 0) Jhead J
  let w := pairBottomOffsets n a b
  have hΓ (i : Fin 2) : ∀ j, IsAdmissibleGKModule ((Δ i) j).gkRep := by
    fin_cases i
    · intro j
      change Fin 2 at j
      fin_cases j
      · exact hhead.1.2
      · exact admissible_castBlock (Nat.one_mul (n 0 + 1)).symm (hδ 0).1.2
    · exact fun _ => (hJ (1 : Fin 2)).1.2
  have hInner (i : Fin 2) :
      ∃ T : HarishChandraPair.coefficientIntertwiners (inducedRep (Δ i) (w i))
        (inducedLie (Δ i) (w i)) (J i).gkRep (J i).gkLie, Function.Surjective T.1 := by
    fin_cases i
    · exact segmentBottomFusionAtRank hBottom (n 0) a rfl (δ 0) Jhead (J (0 : Fin 2))
        (hδ 0) hhead (hJ (0 : Fin 2))
    · exact singletonZeroQuotient (J (1 : Fin 2)) (A.positive (1 : Fin 2)) (hJ (1 : Fin 2)).1
  exact hRefine (pairRank n (pairLengths a b)) B R Γ v J' y
    (fun i => hΓ (ρ⁻¹ i)) (fun i => hInner (ρ⁻¹ i))

end

set_option maxHeartbeats 4500000 in
private theorem appendBottomPairQuotient [MeasurableSpace F] {S : ParameterSystem F}
    (hApp : AppendInducedSurjectionFor F) (hReorder : DecreasingDiscreteInductionReorderFor F S)
    (n : Fin 2 → ℕ) (a b : ℕ) (δ : ∀ i, Block F (n i + 1))
    (Jhead : Block F ((a + 1) * (n 0 + 1))) (J : Blocks F (pairFullShape n a b))
    (x : Fin 2 → ℂ) (ρ : Equiv.Perm (Fin 2))
    (hδ : ∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (δ i) t)
    (hhead : IsAdmissibleGKModule Jhead.gkRep) (hpartner : IsAdmissibleGKModule (J (1 : Fin 2)).gkRep)
    (hmin : (x 0).re - ((a + 1 : ℕ) : ℝ) / 2 ≤ (x 1).re - (b : ℝ) / 2) :
    let k := pairLengths a b
    let k' := pairTailLengths a b
    let x' := segmentBottomHeadCenters x
    let C := segmentBlockShape n k'
    let τ := centeredSegmentPairTailBlocks n a b Jhead J
    let τ' := permutedBlocks (B := C) ρ τ
    let t := permutedParameter (B := C) ρ x'
    let z := bottomExponent a x
    ∀ (q : Equiv.Perm (Fin (∑ i, (k' i + 1)))),
      Antitone (fun j => (segmentParameter k' x' (q j)).re) →
      (∃ Q : InducedMap (permutedBlocks (B := segmentShape n k') q⁻¹ (segmentBlocks k' δ))
          (permutedParameter (B := segmentShape n k') q⁻¹ (segmentParameter k' x')) τ' t,
        Function.Surjective Q.1) →
      ∀ (u : Equiv.Perm (Fin (∑ i, (k i + 1)))),
        Antitone (fun j => (segmentParameter k x (u j)).re) →
        ∃ Q : InducedMap (B' := bottomPairAppendShape n a b ρ)
            (permutedBlocks (B := segmentShape n k) u⁻¹ (segmentBlocks k δ))
            (permutedParameter (B := segmentShape n k) u⁻¹ (segmentParameter k x))
            (appendInducingBlocks τ' (δ 0)) (Fin.snoc t z), Function.Surjective Q.1 := by
  intro k k' x' C τ τ' t z q hq hQ u hu
  let C' := permutedShape C ρ
  let E := bottomPairAppendShape n a b ρ
  let Λ : Blocks F E := appendInducingBlocks τ' (δ 0)
  let v : Fin E.length → ℂ := Fin.snoc t z
  let D := permutedShape (segmentShape n k') q⁻¹
  let Δ := permutedBlocks (B := segmentShape n k') q⁻¹ (segmentBlocks k' δ)
  let s := permutedParameter (B := segmentShape n k') q⁻¹ (segmentParameter k' x')
  let w := restoreBottomOrder a b q
  have hτ (i : Fin 2) : IsAdmissibleGKModule (τ i).gkRep := by
    fin_cases i
    · exact hhead
    · exact hpartner
  have hΔ (i : Fin D.length) : IsAdmissibleGKModule (Δ i).gkRep :=
    (hδ ((segmentPosition k').symm (q i)).1).1.2
  have hV := hApp (pairRank n k') (pairRank n k) (n 0 + 1) (pairTailRank_pos n a b)
    (Nat.succ_pos _) (pairHeadRank n a b) D C' (δ 0) z Δ τ' s t
    (hδ 0).1.2 hΔ (fun i => hτ (ρ⁻¹ i)) hQ
  obtain ⟨hD, hΔD, hsD⟩ := appendHeadFineData n a b δ x q
  obtain ⟨Q, hQ'⟩ : ∃ Q : InducedMap
      (permutedBlocks (B := segmentShape n k) w⁻¹ (segmentBlocks k δ))
      (permutedParameter (B := segmentShape n k) w⁻¹ (segmentParameter k x)) Λ v,
      Function.Surjective Q.1 := by
    exact inducedSurjection_congr (F := F)
      (π := appendInducingBlocks (hd := Nat.succ_pos _) (hM := pairHeadRank n a b) Δ (δ 0))
      (s := (Fin.snoc s z : Fin (D.length + 1) → ℂ)) (τ := Λ) (t := v)
      hD hΔD hsD rfl HEq.rfl HEq.rfl hV
  have hw : Antitone (fun j => (segmentParameter k x (w j)).re) := by
    refine segmentBottomHeadOrder_antitone k x (Nat.succ_pos a) ?_ q hq
    intro i
    fin_cases i
    · exact le_rfl
    · exact hmin
  obtain ⟨U, hU⟩ := hReorder (pairRank n k) (segmentShape n k) (segmentBlocks k δ)
    (segmentParameter k x) u w (fun i => hδ ((segmentPosition k).symm i).1) hu hw
  let π := permutedBlocks (B := segmentShape n k) u⁻¹ (segmentBlocks k δ)
  let p := permutedParameter (B := segmentShape n k) u⁻¹ (segmentParameter k x)
  let π' := permutedBlocks (B := segmentShape n k) w⁻¹ (segmentBlocks k δ)
  let r := permutedParameter (B := segmentShape n k) w⁻¹ (segmentParameter k x)
  change ∃ I : InducedMap π p Λ v, Function.Surjective I.1
  let I : InducedMap π p Λ v := HarishChandraPair.coefficientIntertwinersComp
    (ρV := inducedRep π p) (πV := inducedLie π p) (ρW := inducedRep π' r) (πW := inducedLie π' r)
    (ρX := inducedRep Λ v) (πX := inducedLie Λ v) U Q
  refine ⟨I, ?_⟩
  change Function.Surjective (fun f => Q.1 (U.1 f))
  exact hQ'.comp hU.surjective

/-- Restore a minimal exponent in the last induced segment of a pair.
The first fine label denotes the shortened segment. -/
def CenteredSegmentPairBottomExtensionFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (n : Fin 2 → ℕ) (a b : ℕ) (δ : ∀ i, Block F (n i + 1))
    (Jhead : Block F ((a + 1) * (n 0 + 1))) (J : Blocks F (pairFullShape n a b)) (x : Fin 2 → ℂ),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (δ i) t) →
    IsSegmentQuotient Jhead (δ 0) a (n 0).succ_pos rfl (-(a : ℝ) / 2) →
    (∀ i, IsSegmentQuotient (J i) (δ i) (pairLengths a b i) (n i).succ_pos rfl
      (-((pairLengths a b i : ℕ) : ℝ) / 2)) →
    (x 0).re - ((a + 1 : ℕ) : ℝ) / 2 ≤ (x 1).re - (b : ℝ) / 2 →
    let k := pairLengths a b
    let k' := pairTailLengths a b
    let x' := segmentBottomHeadCenters x
    ∀ (q : Equiv.Perm (Fin (∑ i, (k' i + 1)))),
      Antitone (fun j => (segmentParameter k' x' (q j)).re) →
      (∃ Q : InducedMap (permutedBlocks (B := segmentShape n k') q⁻¹ (segmentBlocks k' δ))
          (permutedParameter (B := segmentShape n k') q⁻¹ (segmentParameter k' x'))
          (permutedBlocks (B := segmentBlockShape n k') swapPair
            (centeredSegmentPairTailBlocks n a b Jhead J))
          (permutedParameter (B := segmentBlockShape n k') swapPair x'),
        Function.Surjective Q.1) →
      ∀ (u : Equiv.Perm (Fin (∑ i, (k i + 1)))),
        Antitone (fun j => (segmentParameter k x (u j)).re) →
        ∃ Q : InducedMap (permutedBlocks (B := segmentShape n k) u⁻¹ (segmentBlocks k δ))
            (permutedParameter (B := segmentShape n k) u⁻¹ (segmentParameter k x))
            (permutedBlocks (B := pairFullShape n a b) swapPair J)
            (permutedParameter (B := pairFullShape n a b) swapPair x),
          Function.Surjective Q.1

set_option maxHeartbeats 4500000 in
private theorem centeredSegmentPairBottomExtensionFor [MeasurableSpace F] {S : ParameterSystem F}
    (hBottom : CenteredSegmentBottomFusionFor F S) (hApp : AppendInducedSurjectionFor F)
    (hRefine : RefinementToBlockSurjectionsFor F) (hReorder : DecreasingDiscreteInductionReorderFor F S) :
    CenteredSegmentPairBottomExtensionFor F S := by
  intro n a b δ Jhead J x hδ hhead hJ hmin k k' x' q hq hQ u hu
  let C := segmentBlockShape n k'
  let τ := permutedBlocks (B := C) swapPair (centeredSegmentPairTailBlocks n a b Jhead J)
  let t := permutedParameter (B := C) swapPair x'
  let B := pairFullShape n a b
  let B' := permutedShape B swapPair
  let R : BlockRefinement B' := fun i => pairBottomRefinement n a b (swapPair⁻¹ i)
  let Γ : ∀ i, Blocks F (R i) := fun i => pairBottomBlocks n a b (δ 0) Jhead J (swapPair⁻¹ i)
  let v : ∀ i, Fin (R i).length → ℂ := fun i => pairBottomOffsets n a b (swapPair⁻¹ i)
  let J' := permutedBlocks (B := B) swapPair J
  let y := permutedParameter (B := B) swapPair x
  let z := bottomExponent a x
  obtain ⟨hShape, hCoeffs, hParams⟩ := bottomFusionFlattenedData n a b (δ 0) Jhead J x
  obtain ⟨T, hT⟩ : ∃ T : InducedMap
      (B := bottomPairAppendShape n a b swapPair) (appendInducingBlocks τ (δ 0))
      (Fin.snoc t z) J' y, Function.Surjective T.1 := by
    exact inducedSurjection_congr (F := F) (π := flattenedBlocks (B := B') (S := R) Γ)
      (s := complexRefinedParameter B' R v y) (τ := J') (t := y)
      hShape hCoeffs hParams rfl HEq.rfl HEq.rfl
      (bottomFusionPairOfOrder hBottom hRefine n a b δ Jhead J x swapPair hδ hhead hJ)
  obtain ⟨Q, hQ'⟩ := appendBottomPairQuotient hApp hReorder n a b δ Jhead J x swapPair
    hδ hhead.1.2 (hJ (1 : Fin 2)).1.2 hmin q hq hQ u hu
  exact ⟨HarishChandraPair.coefficientIntertwinersComp Q T, hT.comp hQ'⟩

/-- Lowest-entry restoration in the second induced segment over both fields. -/
def CenteredSegmentPairBottomExtensionStatement : Prop :=
  CenteredSegmentPairBottomExtensionFor ℝ realParameterSystem ∧
    CenteredSegmentPairBottomExtensionFor ℂ complexParameterSystem

theorem centeredSegmentPairBottomExtension : CenteredSegmentPairBottomExtensionStatement :=
  ⟨centeredSegmentPairBottomExtensionFor centeredSegmentBottomFusion.1 appendInducedSurjection.1
      refinementSurjections.1.1 decreasingDiscreteInductionReorder.1,
    centeredSegmentPairBottomExtensionFor centeredSegmentBottomFusion.2 appendInducedSurjection.2
      refinementSurjections.2.1 decreasingDiscreteInductionReorder.2⟩

end Langlands.NormalizedIntertwining.Archimedean
