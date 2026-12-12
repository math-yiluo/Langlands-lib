import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteWeightedInversion
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealLatticeUpperSingleton

/-! # The real centered pair swap in the weighted strip -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.Geometric
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (swapBlocks)
open private lowerEndpoint upperEndpoint PairQuotient swapPair swappedDiscreteBlocks swappedSegmentQuotients
  segmentConcatenationQuotient inducedSurjection_transport from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairInduction
open private pairQuotient_relabel swapBlocks_mul_self from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairSingletonInduction
open private decreasingInverse_inversion_between_segments from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealCenteredPairOffLatticeQuotient
open private realCenteredPair_nontrivial inducedNontrivial_transport realCenteredPair_embed_of_reflection
  coarseSurjection_of_common_quotients from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealCenteredPairOffLatticeSwap
open private regular_of_antitone from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DecreasingDiscreteInductionReorder
open private segmentParameter_position from
  Langlands.Representation.NormalizedIntertwining.SegmentDiagramRegularLocus

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Every cross-segment endpoint difference is bounded above by the width of
the weighted real discrete-series strip. -/
def RealCenteredPairWeightedBound (k : Fin 2 → ℕ) (x : Fin 2 → ℂ) (t : Fin 2 → ℝ) : Prop :=
  ∀ i j : Fin 2, i ≠ j → upperEndpoint k x i - lowerEndpoint k x j < 1 + |t i - t j|

private theorem weightedBound_reflection {k : Fin 2 → ℕ} {x : Fin 2 → ℂ} {t : Fin 2 → ℝ}
    (hx : RealCenteredPairWeightedBound k x t) :
    RealCenteredPairWeightedBound k (fun i => -star (x i)) t := by
  intro i j hne
  rw [abs_sub_comm (t i) (t j)]
  have h := hx j i hne.symm
  simp only [upperEndpoint, lowerEndpoint, Complex.neg_re, Complex.star_def, Complex.conj_re] at h ⊢
  linarith

private theorem weightedBound_swap {k : Fin 2 → ℕ} {x : Fin 2 → ℂ} {t : Fin 2 → ℝ}
    (hx : RealCenteredPairWeightedBound k x t) :
    RealCenteredPairWeightedBound (swapPair k) (swapPair x) (swapPair t) :=
  fun i j hne => hx (swapBlocks⁻¹ i) (swapBlocks⁻¹ j) ((swapBlocks⁻¹).injective.ne hne)

private theorem fine_in_weighted_strip {k : Fin 2 → ℕ} {x : Fin 2 → ℂ} {t : Fin 2 → ℝ}
    (hx : RealCenteredPairWeightedBound k x t) {i j : Fin (∑ l, (k l + 1))}
    (hne : ((segmentPosition k).symm i).1 ≠ ((segmentPosition k).symm j).1) :
    -(1 + |t ((segmentPosition k).symm i).1 - t ((segmentPosition k).symm j).1|) <
      (segmentParameter k x i - segmentParameter k x j).re := by
  obtain ⟨⟨p, c⟩, rfl⟩ := (segmentPosition k).surjective i
  obtain ⟨⟨q, d⟩, rfl⟩ := (segmentPosition k).surjective j
  simp only [Equiv.symm_apply_apply, segmentParameter_position, Complex.sub_re, Complex.add_re,
    Complex.ofReal_re] at hne ⊢
  have h := hx q p hne.symm
  rw [abs_sub_comm (t q) (t p)] at h
  have hc : (c.val : ℝ) ≤ k p := by exact_mod_cast Nat.le_of_lt_succ c.isLt
  unfold upperEndpoint lowerEndpoint at h
  linarith [Nat.cast_nonneg (α := ℝ) d.val]

set_option maxHeartbeats 3200000 in
private theorem realReorder_of_inverse_regular {N : ℕ} {B : BlockShape N} {π : Blocks ℝ B} (a : ℝˣ)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ t, IsDiscreteSeriesBlock realParameterSystem (π i) t)
    (u : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ)
    (hu : Antitone (fun j => (s (u j)).re))
    (h : IsNormalizedHolomorphicAt realParameterSystem a u⁻¹ π s) :
    ∃ T : InducedMap (permutedBlocks u⁻¹ π) (permutedParameter u⁻¹ s) π s, Function.Bijective T.1 := by
  let σ := u⁻¹
  let B₀ := permutedShape B σ
  let π₀ := permutedBlocks σ π
  let s₀ := permutedParameter σ s
  have hs₀ : Antitone (fun j => (s₀ j).re) := by
    change Antitone (fun j => (s ((u⁻¹)⁻¹ j)).re)
    rwa [inv_inv]
  obtain ⟨P, hP, hPs⟩ := h
  have hV : IsNormalizedValue realParameterSystem a σ π s (P.value s) := ⟨P, hP, hPs, rfl⟩
  have hQ := regular_of_antitone realDiscreteInversionHolomorphy a π₀ s₀ σ⁻¹ (fun j => hπ (σ⁻¹ j)) hs₀
  have hR : IsNormalizedHolomorphicAt realParameterSystem a (B := permutedShape B₀ σ⁻¹) σ⁻¹⁻¹
      (permutedBlocks (B := B₀) σ⁻¹ π₀) (permutedParameter (B := B₀) σ⁻¹ s₀) := by
    change IsNormalizedHolomorphicAt realParameterSystem a (B := permutedShape B (σ⁻¹ * σ)) σ⁻¹⁻¹
      (permutedBlocks (σ⁻¹ * σ) π) (permutedParameter (σ⁻¹ * σ) s)
    rw [inv_mul_cancel, inv_inv]
    exact ⟨P, hP, hPs⟩
  have hbij := normalizedValue_bijective_of_inverse normalizedCocycle.1 (fun i => (hπ i).1) hV hQ hR
  let E := LinearEquiv.ofBijective (P.value s).1 hbij
  exact ⟨⟨E.symm.toLinearMap, LeviTensor.symm_mem_coefficientIntertwiners E (P.value s).2⟩, E.symm.bijective⟩

set_option maxHeartbeats 3600000 in
private theorem realCenteredPairWeightedQuotient (n k : Fin 2 → ℕ) (δ : ∀ i, Block ℝ (n i + 1))
    (J : Blocks ℝ (segmentBlockShape n k)) (x : Fin 2 → ℂ) (t : Fin 2 → ℝ)
    (hδ : ∀ i, (δ i).IsIrreducibleAdmissible ∧ IsDiscreteSeriesBlock realParameterSystem (δ i) (t i))
    (hJ : ∀ i, IsSegmentQuotient (J i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2))
    (hx : RealCenteredPairWeightedBound k x t) : PairQuotient n k δ J x := by
  intro u hu
  let B := segmentShape n k
  let π := segmentBlocks k δ
  let s := segmentParameter k x
  let v (i : Fin B.length) := t ((segmentPosition k).symm i).1
  let a : ℝˣ := 1
  have hπ (i : Fin B.length) := hδ ((segmentPosition k).symm i).1
  have hReg := realDiscreteWeightedInversion a _ B π v hπ u⁻¹ s (by
    intro ij hij
    exact fine_in_weighted_strip hx (decreasingInverse_inversion_between_segments k x u hu hij))
  obtain ⟨T, hT⟩ := realReorder_of_inverse_regular a
    (fun i => ⟨(hπ i).1, v i, (hπ i).2⟩) u s hu hReg
  obtain ⟨Q, hQ⟩ := segmentConcatenationQuotient refinementSurjections.1.1 n k δ J x
    (fun i => (hδ i).1.2) hJ
  exact ⟨HarishChandraPair.coefficientIntertwinersComp T Q, hQ.comp hT.surjective⟩

set_option maxHeartbeats 4400000 in
private theorem weightedPairSurjects (n k : Fin 2 → ℕ) (δ : ∀ i, Block ℝ (n i + 1))
    (J : Blocks ℝ (segmentBlockShape n k)) (x : Fin 2 → ℂ) (t : Fin 2 → ℝ)
    (hδ : ∀ i, (δ i).IsIrreducibleAdmissible ∧ IsDiscreteSeriesBlock realParameterSystem (δ i) (t i))
    (hJ : ∀ i, IsSegmentQuotient (J i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2))
    (hx : RealCenteredPairWeightedBound k x t) :
    ∃ T : InducedMap (permutedBlocks (B := segmentBlockShape n k) swapBlocks J)
        (permutedParameter (B := segmentBlockShape n k) swapBlocks x) J x, Function.Surjective T.1 := by
  let u := Tuple.sort (fun j => -(segmentParameter k x j).re)
  have hu : Antitone (fun j => (segmentParameter k x (u j)).re) :=
    fun _ _ h => neg_le_neg_iff.mp (Tuple.monotone_sort (fun j => -(segmentParameter k x j).re) h)
  let B := segmentShape n k
  let C := segmentBlockShape n k
  let s₀ := permutedParameter (B := B) u⁻¹ (segmentParameter k x)
  let π₀ := permutedBlocks (B := B) u⁻¹ (segmentBlocks k δ)
  let J' := swappedSegmentQuotients J
  let x' := swapPair x
  have hδExist (i : Fin 2) : (δ i).IsIrreducibleAdmissible ∧
      ∃ v, IsDiscreteSeriesBlock realParameterSystem (δ i) v := ⟨(hδ i).1, t i, (hδ i).2⟩
  have hJ' (i : Fin 2) := hJ (swapBlocks⁻¹ i)
  have hπ₀ (j : Fin B.length) := hδExist ((segmentPosition k).symm ((u⁻¹)⁻¹ j)).1
  have hs₀ : Antitone (fun j => (s₀ j).re) := by
    change Antitone (fun j => (segmentParameter k x ((u⁻¹)⁻¹ j)).re)
    rwa [inv_inv]
  obtain ⟨Q, hQ⟩ := realCenteredPairWeightedQuotient n k δ J x t hδ hJ hx u hu
  have hS := realCenteredPairWeightedQuotient (swapPair n) (swapPair k) (swappedDiscreteBlocks δ)
    J' x' (swapPair t) (fun i => hδ (swapBlocks⁻¹ i)) hJ' (weightedBound_swap hx)
  obtain ⟨Q', hQ'⟩ := pairQuotient_relabel n k δ J x swapBlocks (by
    rw [swapBlocks_mul_self]
    exact hS) u hu
  have hRev := realCenteredPairWeightedQuotient n k δ J (fun i => -star (x i))
    t hδ hJ (weightedBound_reflection hx)
  obtain ⟨E, hE⟩ := realCenteredPair_embed_of_reflection n k δ J x hδExist hJ u hu hRev
  have hnz' := realCenteredPair_nontrivial (swapPair n) (swapPair k) (swappedDiscreteBlocks δ) J' x'
    (fun i => hδExist (swapBlocks⁻¹ i)) hJ'
  obtain ⟨hN, hC, hCoeffs, hParams⟩ := inducingData_heq_of_labels (F := ℝ)
    (π := J') (s := x') (π' := permutedBlocks (B := C) swapBlocks J)
    (s' := permutedParameter (B := C) swapBlocks x)
    (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2)) (fun _ => rfl) (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => rfl)
  exact coarseSurjection_of_common_quotients (π := π₀) (s := s₀) hπ₀ hs₀
    (inducedNontrivial_transport hN hC hCoeffs hParams hnz') Q hQ Q' hQ' E hE

set_option maxHeartbeats 2400000 in
private theorem transpose_of_mutual_surjections {N : ℕ} {C D : BlockShape N} {J : Blocks ℝ C}
    {τ : Blocks ℝ D} {x : Fin C.length → ℂ} {y : Fin D.length → ℂ}
    (hC : ∀ i : Fin C.length, (J i).IsIrreducibleAdmissible ∧ HasBlockHermitianPairing (J i) (J i))
    (hD : ∀ i : Fin D.length, (τ i).IsIrreducibleAdmissible ∧ HasBlockHermitianPairing (τ i) (τ i))
    (hForward : ∃ U : InducedMap J (fun i => -star (x i)) τ (fun i => -star (y i)), Function.Surjective U.1)
    (hReverse : ∃ U : InducedMap τ (fun i => -star (y i)) J (fun i => -star (x i)), Function.Surjective U.1) :
    ∃ T : InducedMap τ y J x, Function.Bijective T.1 := by
  have hC₀ (i : Fin C.length) := And.intro (hC i).1 (hC i)
  have hD₀ (i : Fin D.length) := And.intro (hD i).1 (hD i)
  obtain ⟨T, hT⟩ := inducedHermitianTranspose.1 N C D J J τ τ hC₀ hD₀ x y hForward
  obtain ⟨U, hU⟩ := inducedHermitianTranspose.1 N D C τ τ J J hD₀ hC₀ y x hReverse
  refine ⟨T, hT, RealSwapSurjective.surjective_of_injective
    (isAdmissibleGKModule_inducedRep y (fun i => (hD i).1.2))
    (isAdmissibleGKModule_inducedRep x (fun i => (hC i).1.2))
    (kFiniteRep_isFiniteVector _ _)
    (kFiniteRep_continuous (inducedSpace J x) (fun _ hf => hf.1) _)
    T.1 (HarishChandraPair.mem_coefficientIntertwiners.mp T.2).1 hT
    U.1 (HarishChandraPair.mem_coefficientIntertwiners.mp U.2).1 hU⟩

/-- The coarse real centered swap is bijective when the cross-segment
endpoint differences are in the weighted strip. -/
def RealCenteredPairWeightedSwapStatement : Prop :=
  ∀ (n k : Fin 2 → ℕ) (δ : ∀ i, Block ℝ (n i + 1))
    (J : Blocks ℝ (segmentBlockShape n k)) (x : Fin 2 → ℂ) (t : Fin 2 → ℝ),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧ IsDiscreteSeriesBlock realParameterSystem (δ i) (t i)) →
    (∀ i, IsSegmentQuotient (J i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2)) →
    RealCenteredPairWeightedBound k x t →
    ∃ T : InducedMap (permutedBlocks (B := segmentBlockShape n k) swapBlocks J)
        (permutedParameter (B := segmentBlockShape n k) swapBlocks x) J x, Function.Bijective T.1

set_option maxHeartbeats 4900000 in
theorem realCenteredPairWeightedSwap : RealCenteredPairWeightedSwapStatement := by
  intro n k δ J x t hδ hJ hx
  let C := segmentBlockShape n k
  let C' := segmentBlockShape (swapPair n) (swapPair k)
  let D := permutedShape C swapBlocks
  let τ := permutedBlocks (B := C) swapBlocks J
  let y := permutedParameter (B := C) swapBlocks x
  let xD : Fin 2 → ℂ := fun i => -star (x i)
  let yD : Fin 2 → ℂ := fun i => -star (y i)
  let J' := swappedSegmentQuotients J
  let x' := swapPair xD
  have hxD := weightedBound_reflection hx
  have h := weightedPairSurjects (swapPair n) (swapPair k) (swappedDiscreteBlocks δ) J' x' (swapPair t)
    (fun i => hδ (swapBlocks⁻¹ i)) (fun i => hJ (swapBlocks⁻¹ i)) (weightedBound_swap hxD)
  have hIndex (i : Fin 2) : swapBlocks⁻¹ (swapBlocks⁻¹ i) = i := Equiv.swap_apply_self _ _ _
  have hSource := inducingData_heq_of_labels (F := ℝ)
    (π := permutedBlocks (B := C') swapBlocks J') (s := permutedParameter (B := C') swapBlocks x')
    (π' := J) (s' := xD) (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2)) (fun _ => rfl)
    (fun i => congrArg (fun j => (k j + 1) * (n j + 1)) (hIndex i))
    (fun i => by change HEq (J (swapBlocks⁻¹ (swapBlocks⁻¹ i))) (J i); rw [hIndex])
    (fun i => congrArg xD (hIndex i))
  have hTarget := inducingData_heq_of_labels (F := ℝ) (π := J') (s := x') (π' := τ) (s' := yD)
    (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2)) (fun _ => rfl) (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => rfl)
  have hForward : ∃ U : InducedMap J xD τ yD, Function.Surjective U.1 :=
    inducedSurjection_transport hSource.1 hSource.2.1 hSource.2.2.1 hSource.2.2.2
      hTarget.2.1 hTarget.2.2.1 hTarget.2.2.2 h
  have hReverse : ∃ U : InducedMap τ yD J xD, Function.Surjective U.1 :=
    weightedPairSurjects n k δ J xD t hδ hJ hxD
  have hJp (i : Fin 2) : HasBlockHermitianPairing (J i) (J i) := by
    refine segmentQuotientHermitianDual.1 (n i + 1) (n i).succ_pos (δ i) (hδ i).1 ⟨t i, (hδ i).2⟩
      (k i) _ rfl (-(k i : ℝ) / 2) (J i) (J i) (hJ i) ?_
    rw [show -(-(k i : ℝ) / 2) - (k i : ℝ) = -(k i : ℝ) / 2 by ring]
    exact hJ i
  exact transpose_of_mutual_surjections (C := C) (D := D) (J := J) (τ := τ) (x := x) (y := y)
    (fun i => ⟨(hJ i).1, hJp i⟩) (fun i => ⟨(hJ (swapBlocks⁻¹ i)).1, hJp (swapBlocks⁻¹ i)⟩)
    hForward hReverse

/-- In the upper band with a singleton second, the maximal cross-segment
distance is the length offset of the first segment plus the upper gap. -/
theorem realCenteredPairWeightedBound_of_upper {k : Fin 2 → ℕ} {x : Fin 2 → ℂ} {t : Fin 2 → ℝ}
    (hk : k 1 = 0) (hmax : upperEndpoint k x 0 ≤ upperEndpoint k x 1)
    (h : (k 0 : ℝ) + (upperEndpoint k x 1 - upperEndpoint k x 0) < 1 + |t 0 - t 1|) :
    RealCenteredPairWeightedBound k x t := by
  have heq : upperEndpoint k x 1 = lowerEndpoint k x 1 := by simp [upperEndpoint, lowerEndpoint, hk]
  intro i j hne
  fin_cases i <;> fin_cases j
  · exact (hne rfl).elim
  · change upperEndpoint k x 0 - lowerEndpoint k x 1 < 1 + |t 0 - t 1|
    rw [← heq]
    linarith [abs_nonneg (t 0 - t 1)]
  · change upperEndpoint k x 1 - lowerEndpoint k x 0 < 1 + |t 1 - t 0|
    rw [abs_sub_comm (t 1) (t 0)]
    unfold upperEndpoint lowerEndpoint at *
    linarith
  · exact (hne rfl).elim

end Langlands.NormalizedIntertwining.Archimedean
