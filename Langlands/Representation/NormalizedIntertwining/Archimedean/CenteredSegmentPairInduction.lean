import Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairTopExtension
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientExistenceProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.TwoBlockSwapComparison

/-! # Induction on the lengths of two centered segments -/

open scoped BigOperators

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.Geometric
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (swapBlocks)
open private segmentParameter_position from
  Langlands.Representation.NormalizedIntertwining.SegmentDiagramRegularLocus

attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev lowerEndpoint (k : Fin 2 → ℕ) (x : Fin 2 → ℂ) (i : Fin 2) : ℝ :=
  (x i).re - (k i : ℝ) / 2

private abbrev upperEndpoint (k : Fin 2 → ℕ) (x : Fin 2 → ℂ) (i : Fin 2) : ℝ :=
  (x i).re + (k i : ℝ) / 2

private abbrev UnseparatedPair (k : Fin 2 → ℕ) (x : Fin 2 → ℂ) : Prop :=
  ¬ SegmentEndpointsSeparated (lowerEndpoint k x 0) (upperEndpoint k x 0)
    (lowerEndpoint k x 1) (upperEndpoint k x 1)

/-- The swapped product of two centered segment quotients surjects onto the
original product when their shifted endpoints are unseparated. -/
def CenteredSegmentPairReverseSwapFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (n k : Fin 2 → ℕ) (δ : ∀ i, Block F (n i + 1))
    (J : Blocks F (segmentBlockShape n k)) (x : Fin 2 → ℂ),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (δ i) t) →
    (∀ i, IsSegmentQuotient (J i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2)) →
    UnseparatedPair k x →
    ∃ T : InducedMap (permutedBlocks (B := segmentBlockShape n k) swapBlocks J)
        (permutedParameter (B := segmentBlockShape n k) swapBlocks x) J x,
      Function.Surjective T.1

variable {F : Type} [RCLike F]

private def PairQuotient (n k : Fin 2 → ℕ) (δ : ∀ i, Block F (n i + 1))
    (J : Blocks F (segmentBlockShape n k)) (x : Fin 2 → ℂ) : Prop :=
  ∀ (u : Equiv.Perm (Fin (∑ i, (k i + 1)))),
    Antitone (fun j => (segmentParameter k x (u j)).re) →
    ∃ Q : InducedMap (permutedBlocks (B := segmentShape n k) u⁻¹ (segmentBlocks k δ))
        (permutedParameter (B := segmentShape n k) u⁻¹ (segmentParameter k x)) J x,
      Function.Surjective Q.1

private abbrev swapPair {α : Type} (f : Fin 2 → α) := fun i => f (swapBlocks⁻¹ i)

private abbrev swappedDiscreteBlocks {n : Fin 2 → ℕ} (δ : ∀ i, Block F (n i + 1)) :
    ∀ i, Block F (swapPair n i + 1) := fun i => δ (swapBlocks⁻¹ i)

private abbrev swappedSegmentQuotients {n k : Fin 2 → ℕ} (J : Blocks F (segmentBlockShape n k)) :
    Blocks F (segmentBlockShape (swapPair n) (swapPair k)) := fun i => J (swapBlocks⁻¹ i)

private theorem inducedSurjection_transport {N M : ℕ} {B C : BlockShape N} {B' C' : BlockShape M}
    {π : Blocks F B} {π' : Blocks F B'} {τ : Blocks F C} {τ' : Blocks F C'}
    {s : Fin B.length → ℂ} {s' : Fin B'.length → ℂ} {t : Fin C.length → ℂ} {t' : Fin C'.length → ℂ}
    (hN : N = M) (hB : HEq B B') (hπ : HEq π π') (hs : HEq s s')
    (hC : HEq C C') (hτ : HEq τ τ') (ht : HEq t t')
    (h : ∃ Q : InducedMap π s τ t, Function.Surjective Q.1) :
    ∃ Q : InducedMap π' s' τ' t', Function.Surjective Q.1 := by
  subst M
  exact inducedSurjection_congr (eq_of_heq hB) hπ hs (eq_of_heq hC) hτ ht h

set_option maxHeartbeats 4200000 in
private theorem pairQuotient_of_swapped (n k : Fin 2 → ℕ) (δ : ∀ i, Block F (n i + 1))
    (J : Blocks F (segmentBlockShape n k)) (x : Fin 2 → ℂ)
    (hSwap : ∃ T : InducedMap (permutedBlocks (B := segmentBlockShape n k) swapBlocks J)
      (permutedParameter (B := segmentBlockShape n k) swapBlocks x) J x, Function.Surjective T.1)
    (hSwapped : PairQuotient (swapPair n) (swapPair k) (swappedDiscreteBlocks δ)
      (swappedSegmentQuotients J) (swapPair x)) : PairQuotient n k δ J x := by
  intro u hu
  let n' := swapPair n
  let k' := swapPair k
  let δ' := swappedDiscreteBlocks δ
  let J' := swappedSegmentQuotients J
  let x' := swapPair x
  let e := (segmentPosition k').symm.trans
    ((Equiv.sigmaCongrLeft (β := fun i : Fin 2 => Fin (k i + 1)) swapBlocks⁻¹).trans (segmentPosition k))
  have hl : (∑ i, (k' i + 1)) = ∑ i, (k i + 1) :=
    Equiv.sum_comp swapBlocks⁻¹ (fun i => k i + 1)
  let f := finCongr hl
  let u' := f.trans (u.trans e.symm)
  have he (j : Fin (∑ i, (k' i + 1))) : e (u' j) = u (f j) := by
    change e (e.symm (u (f j))) = _
    exact e.apply_symm_apply _
  have hlabel (j : Fin (∑ i, (k' i + 1))) :
      (segmentPosition k).symm (e j) = ⟨swapBlocks⁻¹ ((segmentPosition k').symm j).1,
        ((segmentPosition k').symm j).2⟩ := by
    change (segmentPosition k).symm (segmentPosition k
      ((Equiv.sigmaCongrLeft (β := fun i : Fin 2 => Fin (k i + 1)) swapBlocks⁻¹)
        ((segmentPosition k').symm j))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hparam (j : Fin (∑ i, (k' i + 1))) : segmentParameter k x (e j) = segmentParameter k' x' j := by
    unfold segmentParameter
    rw [hlabel]
  have hu' : Antitone (fun j => (segmentParameter k' x' (u' j)).re) := by
    intro i j hij
    simp only [← hparam, he]
    exact hu (show f i ≤ f j from hij)
  have h := hSwapped u' hu'
  let Γ := permutedBlocks (B := segmentShape n k) u⁻¹ (segmentBlocks k δ)
  let Γ' := permutedBlocks (B := segmentShape n' k') u'⁻¹ (segmentBlocks k' δ')
  let v := permutedParameter (B := segmentShape n k) u⁻¹ (segmentParameter k x)
  let v' := permutedParameter (B := segmentShape n' k') u'⁻¹ (segmentParameter k' x')
  let Ξ := permutedBlocks (B := segmentBlockShape n k) swapBlocks J
  let y := permutedParameter (B := segmentBlockShape n k) swapBlocks x
  have hd := inducingData_heq_of_labels (F := F) (π := Γ') (π' := Γ) (s := v') (s' := v)
    (Equiv.refl _) f (fun _ => rfl) ?_ ?_ ?_
  · have hc := inducingData_heq_of_labels (F := F) (π := J') (π' := Ξ) (s := x') (s' := y)
      (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2)) (fun _ => rfl) (fun _ => rfl)
      (fun _ => HEq.rfl) (fun _ => rfl)
    obtain ⟨Q, hQ⟩ := inducedSurjection_transport (F := F) (π := Γ') (π' := Γ) (s := v') (s' := v)
      (τ := J') (τ' := Ξ) (t := x') (t' := y) hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
      hc.2.1 hc.2.2.1 hc.2.2.2 h
    obtain ⟨T, hT⟩ := hSwap
    exact ⟨HarishChandraPair.coefficientIntertwinersComp Q T, hT.comp hQ⟩
  · intro j
    change n' ((segmentPosition k').symm (u' j)).1 + 1 = n ((segmentPosition k).symm (u (f j))).1 + 1
    rw [← he, hlabel]
  · intro j
    change HEq (δ' ((segmentPosition k').symm (u' j)).1) (δ ((segmentPosition k).symm (u (f j))).1)
    rw [← he, hlabel]
  · intro j
    change segmentParameter k' x' (u' j) = segmentParameter k x (u (f j))
    rw [← he, hparam]

set_option maxHeartbeats 2200000 in
private theorem segmentConcatenationQuotient (hRefine : RefinementToBlockSurjectionsFor F)
    {m : ℕ} (n k : Fin m → ℕ) (δ : ∀ i, Block F (n i + 1))
    (J : Blocks F (segmentBlockShape n k)) (x : Fin m → ℂ)
    (hδ : ∀ i, IsAdmissibleGKModule (δ i).gkRep)
    (hJ : ∀ i, IsSegmentQuotient (J i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2)) :
    ∃ Q : InducedMap (B := segmentShape n k) (segmentBlocks k δ) (segmentParameter k x) J x,
      Function.Surjective Q.1 := by
  let B := segmentBlockShape n k
  let R := segmentRefinement n k
  let Γ := segmentInnerData n k δ
  let v (i : Fin m) (j : Fin (k i + 1)) : ℂ := (↑(segmentQuotientOffsets k (fun i => -(k i : ℝ) / 2) i j) : ℂ)
  have hQ (i : Fin m) : ∃ T : HarishChandraPair.coefficientIntertwiners
      (inducedRep (Γ i) (v i)) (inducedLie (Γ i) (v i)) (J i).gkRep (J i).gkLie,
      Function.Surjective T.1 := by
    obtain ⟨T, hT, hsT⟩ := (hJ i).2
    exact ⟨⟨T, hT⟩, hsT⟩
  have hv : complexRefinedParameter B R v x = segmentParameter k x := by
    funext j
    obtain ⟨⟨i, c⟩, rfl⟩ := (segmentPosition k).surjective j
    rw [segmentParameter_position]
    change x ((segmentPosition k).symm (segmentPosition k ⟨i, c⟩)).1 +
      v ((segmentPosition k).symm (segmentPosition k ⟨i, c⟩)).1
        ((segmentPosition k).symm (segmentPosition k ⟨i, c⟩)).2 = _
    rw [Equiv.symm_apply_apply]
    dsimp [v]
    push_cast
    ring
  have h := hRefine (∑ i, (k i + 1) * (n i + 1)) B R Γ v J x (fun i _ => hδ i) hQ
  change (∃ Q : InducedMap (B := segmentShape n k) (segmentBlocks k δ)
      (complexRefinedParameter B R v x) J x, Function.Surjective Q.1) at h
  rwa [hv] at h

private theorem singletonFirst_antitone (k : Fin 2 → ℕ) (x : Fin 2 → ℂ) (hk : k 0 = 0)
    (hmax : upperEndpoint k x 1 ≤ upperEndpoint k x 0) :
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
    have hc : c.val = 0 := by have := c.isLt; omega
    have hcr : (c.val : ℝ) = 0 := by exact_mod_cast hc
    change (x 1).re + (k 1 : ℝ) / 2 ≤ (x 0).re + (k 0 : ℝ) / 2 at hmax
    linarith [Nat.cast_nonneg (α := ℝ) d.val]

section

variable [MeasurableSpace F] {S : ParameterSystem F}

private def PairInductionAt (S : ParameterSystem F) (l : ℕ) : Prop :=
  ∀ (n k : Fin 2 → ℕ), k 0 + k 1 = l →
    ∀ (δ : ∀ i, Block F (n i + 1)) (J : Blocks F (segmentBlockShape n k)) (x : Fin 2 → ℂ),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (δ i) t) →
    (∀ i, IsSegmentQuotient (J i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2)) →
    UnseparatedPair k x → PairQuotient n k δ J x

set_option maxHeartbeats 4500000 in
private theorem pairInduction_leading (hExist : SegmentQuotientExistenceFor F S)
    (hRefine : RefinementToBlockSurjectionsFor F) (hReorder : DecreasingDiscreteInductionReorderFor F S)
    (hStep : CenteredSegmentPairTopExtensionFor F S) {l : ℕ}
    (ih : ∀ m < l, PairInductionAt S m) (n k : Fin 2 → ℕ) (hlen : k 0 + k 1 = l)
    (δ : ∀ i, Block F (n i + 1)) (J : Blocks F (segmentBlockShape n k)) (x : Fin 2 → ℂ)
    (hδ : ∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (δ i) t)
    (hJ : ∀ i, IsSegmentQuotient (J i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2))
    (hx : UnseparatedPair k x) (hmax : upperEndpoint k x 1 ≤ upperEndpoint k x 0)
    (htie : upperEndpoint k x 1 = upperEndpoint k x 0 → lowerEndpoint k x 1 ≤ lowerEndpoint k x 0) :
    PairQuotient n k δ J x := by
  by_cases hk₀ : k 0 = 0
  · intro u hu
    obtain ⟨Q, hQ⟩ := segmentConcatenationQuotient hRefine n k δ J x (fun i => (hδ i).1.2) hJ
    obtain ⟨T, hT⟩ := hReorder _ (segmentShape n k) (segmentBlocks k δ) (segmentParameter k x)
      u 1 (fun i => hδ ((segmentPosition k).symm i).1) hu (singletonFirst_antitone k x hk₀ hmax)
    exact ⟨HarishChandraPair.coefficientIntertwinersComp T Q, hQ.comp hT.surjective⟩
  · obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero hk₀
    generalize hb : k 1 = b
    have hk : k = ![a + 1, b] := by
      funext i
      fin_cases i
      · exact ha
      · exact hb
    subst k
    let k : Fin 2 → ℕ := ![a + 1, b]
    let k' := segmentTopTailLengths k
    let x' := segmentTopTailCenters x
    obtain ⟨Jtail, hJtail⟩ := hExist (n 0 + 1) (Nat.succ_pos _) (δ 0) (hδ 0).1 (hδ 0).2 a (-(a : ℝ) / 2)
    let J' := centeredSegmentPairTailBlocks n a b Jtail J
    have hJ' (i : Fin 2) : IsSegmentQuotient (J' i) (δ i) (k' i) (n i).succ_pos rfl (-(k' i : ℝ) / 2) := by
      fin_cases i
      · exact hJtail
      · exact hJ (1 : Fin 2)
    have hx' : UnseparatedPair k' x' := segmentTopTail_not_separated k x (Nat.succ_pos a) hmax htie hx
    have hlt : k' 0 + k' 1 < l := by
      change a + b < l
      change a + 1 + b = l at hlen
      omega
    let q := Tuple.sort (fun j => -(segmentParameter k' x' j).re)
    have hq : Antitone (fun j => (segmentParameter k' x' (q j)).re) :=
      fun _ _ h => neg_le_neg_iff.mp (Tuple.monotone_sort (fun j => -(segmentParameter k' x' j).re) h)
    have hTail := ih _ hlt n k' rfl δ J' x' hδ hJ' hx' q hq
    exact hStep n a b δ Jtail J x hδ hJtail hJ hmax q hq hTail

set_option maxHeartbeats 4000000 in
private theorem centeredSegmentPairQuotientFor_of_reverseSwap (hExist : SegmentQuotientExistenceFor F S)
    (hRefine : RefinementToBlockSurjectionsFor F) (hReorder : DecreasingDiscreteInductionReorderFor F S)
    (hStep : CenteredSegmentPairTopExtensionFor F S) (hSwap : CenteredSegmentPairReverseSwapFor F S) :
    CenteredSegmentPairQuotientFor F S := by
  have hAll (l : ℕ) : PairInductionAt S l := by
    induction l using Nat.strong_induction_on with
    | h l ih =>
      intro n k hlen δ J x hδ hJ hx
      by_cases hor : upperEndpoint k x 1 ≤ upperEndpoint k x 0 ∧
          (upperEndpoint k x 1 = upperEndpoint k x 0 → lowerEndpoint k x 1 ≤ lowerEndpoint k x 0)
      · exact pairInduction_leading hExist hRefine hReorder hStep ih n k hlen δ J x hδ hJ hx hor.1 hor.2
      · have hmax : upperEndpoint k x 0 ≤ upperEndpoint k x 1 := by
          by_contra! h
          exact hor ⟨h.le, fun he => (h.ne he).elim⟩
        have htie (he : upperEndpoint k x 0 = upperEndpoint k x 1) :
            lowerEndpoint k x 0 ≤ lowerEndpoint k x 1 := by
          by_contra! h
          exact hor ⟨he.ge, fun _ => h.le⟩
        have hlen' : swapPair k 0 + swapPair k 1 = l := by
          simpa [swapPair, swapBlocks, add_comm] using hlen
        have hx' : UnseparatedPair (swapPair k) (swapPair x) := by
          simpa [UnseparatedPair, lowerEndpoint, upperEndpoint, swapPair, swapBlocks,
            SegmentEndpointsSeparated, or_comm] using hx
        have hmax' : upperEndpoint (swapPair k) (swapPair x) 1 ≤ upperEndpoint (swapPair k) (swapPair x) 0 := by
          simpa [upperEndpoint, swapPair, swapBlocks] using hmax
        have htie' : upperEndpoint (swapPair k) (swapPair x) 1 = upperEndpoint (swapPair k) (swapPair x) 0 →
            lowerEndpoint (swapPair k) (swapPair x) 1 ≤ lowerEndpoint (swapPair k) (swapPair x) 0 := by
          simpa [lowerEndpoint, upperEndpoint, swapPair, swapBlocks] using htie
        apply pairQuotient_of_swapped n k δ J x (hSwap n k δ J x hδ hJ hx)
        exact pairInduction_leading hExist hRefine hReorder hStep ih (swapPair n) (swapPair k) hlen'
          (swappedDiscreteBlocks δ) (swappedSegmentQuotients J) (swapPair x)
          (fun i => hδ (swapBlocks⁻¹ i)) (fun i => hJ (swapBlocks⁻¹ i)) hx' hmax' htie'
  intro n k δ J x hδ hJ hx
  exact hAll _ n k rfl δ J x hδ hJ hx

end

/-- A surjective reverse swap for unseparated centered pairs suffices for the
existence of their decreasing fine quotients. -/
def CenteredSegmentPairInductionStatement : Prop :=
  (CenteredSegmentPairReverseSwapFor ℝ realParameterSystem → CenteredSegmentPairQuotientFor ℝ realParameterSystem) ∧
    (CenteredSegmentPairReverseSwapFor ℂ complexParameterSystem → CenteredSegmentPairQuotientFor ℂ complexParameterSystem)

theorem centeredSegmentPairInduction : CenteredSegmentPairInductionStatement :=
  ⟨centeredSegmentPairQuotientFor_of_reverseSwap segmentQuotientExistence.1 refinementSurjections.1.1
    decreasingDiscreteInductionReorder.1 centeredSegmentPairTopExtension.1,
  centeredSegmentPairQuotientFor_of_reverseSwap segmentQuotientExistence.2 refinementSurjections.2.1
    decreasingDiscreteInductionReorder.2 centeredSegmentPairTopExtension.2⟩

end Langlands.NormalizedIntertwining.Archimedean
