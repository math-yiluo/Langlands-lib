import Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairEndpointChoice
import Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSingletonSegmentSwap
import Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairCrossedTopExtension
import Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairCrossedBottomExtension

/-! # Induction on centered segment lengths using singleton swaps -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.Geometric
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (swapBlocks)
open private segmentParameter_position from
  Langlands.Representation.NormalizedIntertwining.SegmentDiagramRegularLocus
open private lowerEndpoint upperEndpoint UnseparatedPair PairQuotient PairInductionAt
  swapPair swappedDiscreteBlocks swappedSegmentQuotients inducedSurjection_transport
  pairQuotient_of_swapped segmentConcatenationQuotient singletonFirst_antitone pairInduction_leading from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairInduction
open private pairLengths pairTailLengths topExponent from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairTopExtension
open private bottomExponent from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairBottomExtension

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F]

private abbrev PairQuotientInOrder (n k : Fin 2 → ℕ) (δ : ∀ i, Block F (n i + 1))
    (J : Blocks F (segmentBlockShape n k)) (x : Fin 2 → ℂ) (ρ : Equiv.Perm (Fin 2)) : Prop :=
  ∀ (u : Equiv.Perm (Fin (∑ i, (k i + 1)))),
    Antitone (fun j => (segmentParameter k x (u j)).re) →
    ∃ Q : InducedMap (permutedBlocks (B := segmentShape n k) u⁻¹ (segmentBlocks k δ))
        (permutedParameter (B := segmentShape n k) u⁻¹ (segmentParameter k x))
        (permutedBlocks (B := segmentBlockShape n k) ρ J)
        (permutedParameter (B := segmentBlockShape n k) ρ x),
      Function.Surjective Q.1

private theorem swapBlocks_mul_self : swapBlocks * swapBlocks = 1 :=
  Equiv.ext (fun i => Equiv.swap_apply_self _ _ i)

private theorem unseparated_swap {k : Fin 2 → ℕ} {x : Fin 2 → ℂ} (hx : UnseparatedPair k x) :
    UnseparatedPair (swapPair k) (swapPair x) := by
  simpa [UnseparatedPair, lowerEndpoint, upperEndpoint, swapPair, swapBlocks,
    SegmentEndpointsSeparated, or_comm] using hx

set_option maxHeartbeats 4800000 in
private theorem pairQuotient_relabel (n k : Fin 2 → ℕ) (δ : ∀ i, Block F (n i + 1))
    (J : Blocks F (segmentBlockShape n k)) (x : Fin 2 → ℂ) (ρ : Equiv.Perm (Fin 2))
    (h : PairQuotientInOrder (swapPair n) (swapPair k) (swappedDiscreteBlocks δ)
      (swappedSegmentQuotients J) (swapPair x) (ρ * swapBlocks)) :
    PairQuotientInOrder n k δ J x ρ := by
  intro u hu
  let k' := swapPair k
  let n' := swapPair n
  let δ' := swappedDiscreteBlocks δ
  let J' := swappedSegmentQuotients J
  let x' := swapPair x
  let ρ' := ρ * swapBlocks
  let e := (segmentPosition k').symm.trans
    ((Equiv.sigmaCongrLeft (β := fun i : Fin 2 => Fin (k i + 1)) swapBlocks⁻¹).trans (segmentPosition k))
  let f := finCongr (Equiv.sum_comp swapBlocks⁻¹ (fun i => k i + 1))
  let u' := f.trans (u.trans e.symm)
  have he (j : Fin (∑ i, (k' i + 1))) : e (u' j) = u (f j) := e.apply_symm_apply _
  have hlabel (j : Fin (∑ i, (k' i + 1))) :
      (segmentPosition k).symm (e j) = ⟨swapBlocks⁻¹ ((segmentPosition k').symm j).1,
        ((segmentPosition k').symm j).2⟩ := by
    change (segmentPosition k).symm (segmentPosition k
      ((Equiv.sigmaCongrLeft (β := fun i : Fin 2 => Fin (k i + 1)) swapBlocks⁻¹)
        ((segmentPosition k').symm j))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hparam (j : Fin (∑ i, (k' i + 1))) :
      segmentParameter k x (e j) = segmentParameter k' x' j := by
    unfold segmentParameter
    rw [hlabel]
  have hu' : Antitone (fun j => (segmentParameter k' x' (u' j)).re) := by
    intro i j hij
    simp only [← hparam, he]
    exact hu (show f i ≤ f j from hij)
  let Γ := permutedBlocks (B := segmentShape n k) u⁻¹ (segmentBlocks k δ)
  let Γ' := permutedBlocks (B := segmentShape n' k') u'⁻¹ (segmentBlocks k' δ')
  let v := permutedParameter (B := segmentShape n k) u⁻¹ (segmentParameter k x)
  let v' := permutedParameter (B := segmentShape n' k') u'⁻¹ (segmentParameter k' x')
  have hd := inducingData_heq_of_labels (F := F) (π := Γ') (π' := Γ) (s := v') (s' := v)
    (Equiv.refl _) f (fun _ => rfl) ?_ ?_ ?_
  · have hIndex (j : Fin 2) : swapBlocks⁻¹ (ρ'⁻¹ j) = ρ⁻¹ j := by
      change Equiv.swap 0 1 (Equiv.swap 0 1 (ρ⁻¹ j)) = _
      exact Equiv.swap_apply_self _ _ _
    have hc := inducingData_heq_of_labels (F := F)
      (π := permutedBlocks (B := segmentBlockShape n' k') ρ' J')
      (π' := permutedBlocks (B := segmentBlockShape n k) ρ J)
      (s := permutedParameter (B := segmentBlockShape n' k') ρ' x')
      (s' := permutedParameter (B := segmentBlockShape n k) ρ x)
      (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2)) (fun _ => rfl) ?_ ?_ ?_
    · exact inducedSurjection_transport hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
        hc.2.1 hc.2.2.1 hc.2.2.2 (h u' hu')
    · intro j
      change (k (swapBlocks⁻¹ (ρ'⁻¹ j)) + 1) * (n (swapBlocks⁻¹ (ρ'⁻¹ j)) + 1) =
        (k (ρ⁻¹ j) + 1) * (n (ρ⁻¹ j) + 1)
      rw [hIndex]
    · intro j
      change HEq (J (swapBlocks⁻¹ (ρ'⁻¹ j))) (J (ρ⁻¹ j))
      rw [hIndex]
    · intro j
      exact congrArg x (hIndex j)
  · intro j
    change n' ((segmentPosition k').symm (u' j)).1 + 1 = n ((segmentPosition k).symm (u (f j))).1 + 1
    rw [← he, hlabel]
  · intro j
    change HEq (δ' ((segmentPosition k').symm (u' j)).1) (δ ((segmentPosition k).symm (u (f j))).1)
    rw [← he, hlabel]
  · intro j
    change segmentParameter k' x' (u' j) = segmentParameter k x (u (f j))
    rw [← he, hparam]

private theorem singletonLast_antitone (k : Fin 2 → ℕ) (x : Fin 2 → ℂ) (hk : k 1 = 0)
    (hmin : lowerEndpoint k x 1 ≤ lowerEndpoint k x 0) :
    Antitone (fun j => (segmentParameter k x j).re) := by
  intro i j hij
  obtain ⟨⟨p, c⟩, rfl⟩ := (segmentPosition k).surjective i
  obtain ⟨⟨q, d⟩, rfl⟩ := (segmentPosition k).surjective j
  simp only [segmentParameter_position, Complex.add_re, Complex.ofReal_re]
  have hlex := BlockShape.finSigmaFinEquiv_lt_iff (L := fun i => k i + 1) ⟨q, d⟩ ⟨p, c⟩
  have hpq : p ≤ q := le_of_not_gt (fun h => (not_lt_of_ge hij) (hlex.mpr (Or.inl h)))
  by_cases hp : p = q
  · subst q
    have hc : c.val ≤ d.val := le_of_not_gt (fun h => (not_lt_of_ge hij) (hlex.mpr (Or.inr ⟨rfl, h⟩)))
    have hr : (c.val : ℝ) ≤ d.val := by exact_mod_cast hc
    linarith
  · have hpq' : p < q := lt_of_le_of_ne hpq hp
    have hp₀ : p = 0 := by omega
    have hq₁ : q = 1 := by omega
    subst p
    subst q
    have hd : d.val = 0 := by have := d.isLt; omega
    have hdr : (d.val : ℝ) = 0 := by exact_mod_cast hd
    have hc : (c.val : ℝ) ≤ k 0 := by exact_mod_cast Nat.le_of_lt_succ c.isLt
    have hkr : (k 1 : ℝ) = 0 := by rw [hk, Nat.cast_zero]
    change (x 1).re - (k 1 : ℝ) / 2 ≤ (x 0).re - (k 0 : ℝ) / 2 at hmin
    linarith

section

variable [MeasurableSpace F] {S : ParameterSystem F}

private theorem pairQuotient_of_concatenation (hRefine : RefinementToBlockSurjectionsFor F)
    (hReorder : DecreasingDiscreteInductionReorderFor F S)
    (n k : Fin 2 → ℕ) (δ : ∀ i, Block F (n i + 1))
    (J : Blocks F (segmentBlockShape n k)) (x : Fin 2 → ℂ)
    (hδ : ∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (δ i) t)
    (hJ : ∀ i, IsSegmentQuotient (J i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2))
    (hx : Antitone (fun j => (segmentParameter k x j).re)) : PairQuotient n k δ J x := by
  intro u hu
  obtain ⟨Q, hQ⟩ := segmentConcatenationQuotient hRefine n k δ J x (fun i => (hδ i).1.2) hJ
  obtain ⟨T, hT⟩ := hReorder _ (segmentShape n k) (segmentBlocks k δ) (segmentParameter k x)
    u 1 (fun i => hδ ((segmentPosition k).symm i).1) hu hx
  exact ⟨HarishChandraPair.coefficientIntertwinersComp T Q, hQ.comp hT.surjective⟩

set_option maxHeartbeats 3600000 in
private theorem shortenedPairQuotients (hExist : SegmentQuotientExistenceFor F S)
    {l : ℕ} (ih : ∀ m < l, PairInductionAt S m) (n : Fin 2 → ℕ) (a b : ℕ) (hlen : a + 1 + b = l)
    (δ : ∀ i, Block F (n i + 1)) (J : Blocks F (segmentBlockShape n (pairLengths a b)))
    (x' : Fin 2 → ℂ)
    (hδ : ∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (δ i) t)
    (hJ : ∀ i, IsSegmentQuotient (J i) (δ i) (pairLengths a b i) (n i).succ_pos rfl
      (-((pairLengths a b i : ℕ) : ℝ) / 2))
    (hx' : UnseparatedPair (pairTailLengths a b) x') :
    ∃ Jpart : Block F ((a + 1) * (n 0 + 1)),
      IsSegmentQuotient Jpart (δ 0) a (n 0).succ_pos rfl (-(a : ℝ) / 2) ∧
      let J' := centeredSegmentPairTailBlocks n a b Jpart J
      PairQuotient n (pairTailLengths a b) δ J' x' ∧
        PairQuotientInOrder n (pairTailLengths a b) δ J' x' swapBlocks := by
  obtain ⟨Jpart, hJpart⟩ := hExist (n 0 + 1) (Nat.succ_pos _) (δ 0) (hδ 0).1 (hδ 0).2 a (-(a : ℝ) / 2)
  let k' := pairTailLengths a b
  let J' := centeredSegmentPairTailBlocks n a b Jpart J
  have hJ' (i : Fin 2) : IsSegmentQuotient (J' i) (δ i) (k' i) (n i).succ_pos rfl (-(k' i : ℝ) / 2) := by
    fin_cases i
    · exact hJpart
    · exact hJ (1 : Fin 2)
  have hlt : k' 0 + k' 1 < l := by
    change a + b < l
    omega
  have hlt' : swapPair k' 0 + swapPair k' 1 < l := by
    simpa [swapPair, swapBlocks, add_comm] using hlt
  refine ⟨Jpart, hJpart, ih _ hlt n k' rfl δ J' x' hδ hJ' hx', ?_⟩
  apply pairQuotient_relabel n k' δ J' x' swapBlocks
  rw [swapBlocks_mul_self]
  exact ih _ hlt' (swapPair n) (swapPair k') rfl (swappedDiscreteBlocks δ)
    (swappedSegmentQuotients J') (swapPair x') (fun i => hδ (swapBlocks⁻¹ i))
    (fun i => hJ' (swapBlocks⁻¹ i)) (unseparated_swap hx')

private theorem segmentParameter_has_decreasing_order (k : Fin 2 → ℕ) (x : Fin 2 → ℂ) :
    ∃ q : Equiv.Perm (Fin (∑ i, (k i + 1))), Antitone (fun i => (segmentParameter k x (q i)).re) :=
  ⟨Tuple.sort (fun i => -(segmentParameter k x i).re),
    fun _ _ h => neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -(segmentParameter k x i).re) h)⟩

set_option maxHeartbeats 5000000 in
private theorem pairInduction_crossedTop (hExist : SegmentQuotientExistenceFor F S)
    (hStep : CenteredSegmentPairCrossedTopExtensionFor F S)
    (hOrdered : CenteredSingletonSegmentOrderedSwapsFor F S)
    {l : ℕ} (ih : ∀ m < l, PairInductionAt S m) (n k : Fin 2 → ℕ) (hlen : k 0 + k 1 = l)
    (δ : ∀ i, Block F (n i + 1)) (J : Blocks F (segmentBlockShape n k)) (x : Fin 2 → ℂ)
    (hδ : ∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (δ i) t)
    (hJ : ∀ i, IsSegmentQuotient (J i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2))
    (hx : UnseparatedPair k x) (hk : k 0 ≠ 0) (hmax : upperEndpoint k x 1 ≤ upperEndpoint k x 0)
    (htie : upperEndpoint k x 1 = upperEndpoint k x 0 → lowerEndpoint k x 1 ≤ lowerEndpoint k x 0)
    (hgap : upperEndpoint k x 0 - upperEndpoint k x 1 < 1) :
    PairQuotientInOrder n k δ J x swapBlocks := by
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero hk
  generalize hb : k 1 = b
  have heq : k = pairLengths a b := by
    funext i
    fin_cases i
    · exact ha
    · exact hb
  subst k
  let x' := segmentTopTailCenters x
  have hx' := segmentTopTail_not_separated (pairLengths a b) x (Nat.succ_pos a) hmax htie hx
  obtain ⟨Jtail, hJtail, _, hQ⟩ := shortenedPairQuotients hExist ih n a b hlen δ J x' hδ hJ hx'
  obtain ⟨q, hq⟩ := segmentParameter_has_decreasing_order (pairTailLengths a b) x'
  have hSwap := (hOrdered n b δ (J (1 : Fin 2)) (topExponent a x) (x 1) hδ (hJ (1 : Fin 2))).1
    (by simpa [upperEndpoint, pairLengths, topExponent, add_comm] using hmax)
    (by simpa [upperEndpoint, pairLengths, topExponent, add_comm] using hgap)
  exact hStep n a b δ Jtail J x hδ hJtail hJ hmax hSwap q hq (hQ q hq)

set_option maxHeartbeats 5000000 in
private theorem pairInduction_bottom (hExist : SegmentQuotientExistenceFor F S)
    (hStep : CenteredSegmentPairBottomExtensionFor F S)
    (hCross : CenteredSegmentPairCrossedBottomExtensionFor F S)
    (hOrdered : CenteredSingletonSegmentOrderedSwapsFor F S)
    {l : ℕ} (ih : ∀ m < l, PairInductionAt S m) (n k : Fin 2 → ℕ) (hlen : k 0 + k 1 = l)
    (δ : ∀ i, Block F (n i + 1)) (J : Blocks F (segmentBlockShape n k)) (x : Fin 2 → ℂ)
    (hδ : ∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (δ i) t)
    (hJ : ∀ i, IsSegmentQuotient (J i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2))
    (hx : UnseparatedPair k x) (hk : k 0 ≠ 0) (hmin : lowerEndpoint k x 0 ≤ lowerEndpoint k x 1)
    (htie : lowerEndpoint k x 0 = lowerEndpoint k x 1 → upperEndpoint k x 0 ≤ upperEndpoint k x 1) :
    PairQuotientInOrder n k δ J x swapBlocks ∧
      (lowerEndpoint k x 1 - lowerEndpoint k x 0 < 1 → PairQuotient n k δ J x) := by
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero hk
  generalize hb : k 1 = b
  have heq : k = pairLengths a b := by
    funext i
    fin_cases i
    · exact ha
    · exact hb
  subst k
  let x' := segmentBottomHeadCenters x
  have hx' := segmentBottomHead_not_separated (pairLengths a b) x (Nat.succ_pos a) hmin htie hx
  obtain ⟨Jhead, hJhead, hQ, hRev⟩ := shortenedPairQuotients hExist ih n a b hlen δ J x' hδ hJ hx'
  obtain ⟨q, hq⟩ := segmentParameter_has_decreasing_order (pairTailLengths a b) x'
  refine ⟨hStep n a b δ Jhead J x hδ hJhead hJ hmin q hq (hRev q hq), ?_⟩
  intro hgap
  have hSwap := (hOrdered n b δ (J (1 : Fin 2)) (bottomExponent a x) (x 1) hδ (hJ (1 : Fin 2))).2
    (by simpa [lowerEndpoint, pairLengths, bottomExponent, sub_eq_add_neg, add_comm] using hmin)
    (by simpa [lowerEndpoint, pairLengths, bottomExponent, sub_eq_add_neg, add_comm] using hgap)
  exact hCross n a b δ Jhead J x hδ hJhead hJ hmin hSwap q hq (hQ q hq)

set_option maxHeartbeats 6000000 in
private theorem pairQuotientFor_of_singletonSwaps (hExist : SegmentQuotientExistenceFor F S)
    (hRefine : RefinementToBlockSurjectionsFor F) (hReorder : DecreasingDiscreteInductionReorderFor F S)
    (hTop : CenteredSegmentPairTopExtensionFor F S) (hCrossTop : CenteredSegmentPairCrossedTopExtensionFor F S)
    (hBottom : CenteredSegmentPairBottomExtensionFor F S)
    (hCrossBottom : CenteredSegmentPairCrossedBottomExtensionFor F S)
    (hSwap : CenteredSingletonSegmentReverseSwapFor F S) : CenteredSegmentPairQuotientFor F S := by
  have hOrdered := centeredSingletonSegmentOrderedSwaps_of_reverseSwap hSwap
  have hAll (l : ℕ) : PairInductionAt S l := by
    induction l using Nat.strong_induction_on with
    | h l ih =>
      intro n k hlen δ J x hδ hJ hx
      have hlen' : swapPair k 0 + swapPair k 1 = l := by
        simpa [swapPair, swapBlocks, add_comm] using hlen
      rcases centeredSegmentPairEndpointChoice k x hx with
        ⟨hmax, htie⟩ | ⟨hmax, htie, hgap⟩ | ⟨hmin, htie⟩ | ⟨hmin, htie, hgap⟩
      · exact pairInduction_leading hExist hRefine hReorder hTop ih n k hlen δ J x hδ hJ hx hmax htie
      · by_cases hk : k 1 = 0
        · apply pairQuotient_of_swapped n k δ J x (hSwap n k δ J x hδ hJ (Or.inl ⟨hk, hmax, hgap⟩))
          exact pairQuotient_of_concatenation hRefine hReorder (swapPair n) (swapPair k)
            (swappedDiscreteBlocks δ) (swappedSegmentQuotients J) (swapPair x)
            (fun i => hδ (swapBlocks⁻¹ i)) (fun i => hJ (swapBlocks⁻¹ i))
            (singletonFirst_antitone (swapPair k) (swapPair x) hk hmax)
        · change PairQuotientInOrder n k δ J x 1
          apply pairQuotient_relabel n k δ J x 1
          rw [one_mul]
          exact pairInduction_crossedTop hExist hCrossTop hOrdered ih (swapPair n) (swapPair k) hlen'
            (swappedDiscreteBlocks δ) (swappedSegmentQuotients J) (swapPair x)
            (fun i => hδ (swapBlocks⁻¹ i)) (fun i => hJ (swapBlocks⁻¹ i)) (unseparated_swap hx) hk hmax htie hgap
      · by_cases hk : k 1 = 0
        · exact pairQuotient_of_concatenation hRefine hReorder n k δ J x hδ hJ
            (singletonLast_antitone k x hk hmin)
        · change PairQuotientInOrder n k δ J x 1
          apply pairQuotient_relabel n k δ J x 1
          rw [one_mul]
          exact (pairInduction_bottom hExist hBottom hCrossBottom hOrdered ih (swapPair n) (swapPair k) hlen'
            (swappedDiscreteBlocks δ) (swappedSegmentQuotients J) (swapPair x)
            (fun i => hδ (swapBlocks⁻¹ i)) (fun i => hJ (swapBlocks⁻¹ i)) (unseparated_swap hx) hk hmin htie).1
      · by_cases hk : k 0 = 0
        · apply pairQuotient_of_swapped n k δ J x (hSwap n k δ J x hδ hJ (Or.inr ⟨hk, hmin, hgap⟩))
          exact pairQuotient_of_concatenation hRefine hReorder (swapPair n) (swapPair k)
            (swappedDiscreteBlocks δ) (swappedSegmentQuotients J) (swapPair x)
            (fun i => hδ (swapBlocks⁻¹ i)) (fun i => hJ (swapBlocks⁻¹ i))
            (singletonLast_antitone (swapPair k) (swapPair x) hk hmin)
        · exact (pairInduction_bottom hExist hBottom hCrossBottom hOrdered ih n k hlen
            δ J x hδ hJ hx hk hmin htie).2 hgap
  intro n k δ J x hδ hJ hx
  exact hAll _ n k rfl δ J x hδ hJ hx

end

/-- In both archimedean fields the decreasing fine quotient for an unseparated
pair follows from reverse swaps in the singleton endpoint bands. -/
def CenteredSegmentPairSingletonInductionStatement : Prop :=
  (CenteredSingletonSegmentReverseSwapFor ℝ realParameterSystem →
    CenteredSegmentPairQuotientFor ℝ realParameterSystem) ∧
  (CenteredSingletonSegmentReverseSwapFor ℂ complexParameterSystem →
    CenteredSegmentPairQuotientFor ℂ complexParameterSystem)

theorem centeredSegmentPairSingletonInduction : CenteredSegmentPairSingletonInductionStatement :=
  ⟨pairQuotientFor_of_singletonSwaps segmentQuotientExistence.1 refinementSurjections.1.1
    decreasingDiscreteInductionReorder.1 centeredSegmentPairTopExtension.1
    centeredSegmentPairCrossedTopExtension.1 centeredSegmentPairBottomExtension.1
    centeredSegmentPairCrossedBottomExtension.1,
  pairQuotientFor_of_singletonSwaps segmentQuotientExistence.2 refinementSurjections.2.1
    decreasingDiscreteInductionReorder.2 centeredSegmentPairTopExtension.2
    centeredSegmentPairCrossedTopExtension.2 centeredSegmentPairBottomExtension.2
    centeredSegmentPairCrossedBottomExtension.2⟩

end Langlands.NormalizedIntertwining.Archimedean
