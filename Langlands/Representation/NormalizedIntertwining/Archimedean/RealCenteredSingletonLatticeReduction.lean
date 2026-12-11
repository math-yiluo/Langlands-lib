import Langlands.Representation.NormalizedIntertwining.Archimedean.RealCenteredPairOffLatticeSwap
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealCenteredSegmentPairReduction

/-! # Reduction to real singleton swaps on the discrete-series lattice -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.Geometric
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (swapBlocks)
open private lowerEndpoint upperEndpoint UnseparatedPair PairQuotient
  swapPair swappedDiscreteBlocks swappedSegmentQuotients segmentConcatenationQuotient from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairInduction
open private pairQuotient_relabel swapBlocks_mul_self from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairSingletonInduction
open private realReorder_from_decreasing from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealCenteredPairOffLatticeQuotient
open private realCenteredPair_nontrivial inducedNontrivial_transport realCenteredPair_embed_of_reflection
  coarseSurjection_of_common_quotients from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealCenteredPairOffLatticeSwap
open private realDiscreteSeries_rank_le_two from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealCenteredSegmentPairReduction
open private segmentParameter_position from
  Langlands.Representation.NormalizedIntertwining.SegmentDiagramRegularLocus

attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev SingletonEndpointBand (k : Fin 2 → ℕ) (x : Fin 2 → ℂ) : Prop :=
  (k 1 = 0 ∧ upperEndpoint k x 0 ≤ upperEndpoint k x 1 ∧
    upperEndpoint k x 1 - upperEndpoint k x 0 < 1) ∨
  (k 0 = 0 ∧ lowerEndpoint k x 0 ≤ lowerEndpoint k x 1 ∧
    lowerEndpoint k x 1 - lowerEndpoint k x 0 < 1)

/-- In the upper and lower singleton endpoint bands, the real reverse swap
when the other segment is longer, the pair lies on the discrete-series
lattice, and some underlying discrete series has rank two. -/
def RealRankTwoLatticeSingletonReverseSwap : Prop :=
  ∀ (n k : Fin 2 → ℕ) (δ : ∀ i, Block ℝ (n i + 1))
    (J : Blocks ℝ (segmentBlockShape n k)) (x : Fin 2 → ℂ) (t : Fin 2 → ℝ),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧ IsDiscreteSeriesBlock realParameterSystem (δ i) (t i)) →
    (∀ i, IsSegmentQuotient (J i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2)) →
    (∃ i, n i = 1) → 0 < k 0 + k 1 → ¬ RealCenteredPairOffLattice k x t →
    SingletonEndpointBand k x →
    ∃ T : InducedMap (permutedBlocks (B := segmentBlockShape n k) swapBlocks J)
        (permutedParameter (B := segmentBlockShape n k) swapBlocks x) J x, Function.Surjective T.1

private theorem endpointBand_unseparated {k : Fin 2 → ℕ} {x : Fin 2 → ℂ} (h : SingletonEndpointBand k x) :
    UnseparatedPair k x := by
  rcases h with ⟨_, hmax, hgap⟩ | ⟨_, hmin, hgap⟩
  · rintro (⟨_, hb⟩ | ⟨_, hb⟩) <;> linarith
  · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> linarith

private theorem singleton_parameter {k : Fin 2 → ℕ} (hk : ∀ i, k i = 0) (x : Fin 2 → ℂ)
    (j : Fin (∑ i, (k i + 1))) : segmentParameter k x j = x ((segmentPosition k).symm j).1 := by
  obtain ⟨⟨i, c⟩, rfl⟩ := (segmentPosition k).surjective j
  have hc : c.val = 0 := by
    have hc' : c.val ≤ k i := Nat.le_of_lt_succ c.isLt
    have hk' := hk i
    omega
  simp [segmentParameter_position, hk i, hc]

set_option maxHeartbeats 2600000 in
private theorem singletonPairQuotient (n k : Fin 2 → ℕ) (δ : ∀ i, Block ℝ (n i + 1))
    (J : Blocks ℝ (segmentBlockShape n k)) (x : Fin 2 → ℂ) (t : Fin 2 → ℝ)
    (hδ : ∀ i, (δ i).IsIrreducibleAdmissible ∧ IsDiscreteSeriesBlock realParameterSystem (δ i) (t i))
    (hJ : ∀ i, IsSegmentQuotient (J i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2))
    (hk : ∀ i, k i = 0) (hx : |(x 0).re - (x 1).re| < 1) :
    PairQuotient n k δ J x := by
  intro u hu
  let B := segmentShape n k
  let π := segmentBlocks k δ
  let v (i : Fin B.length) := t ((segmentPosition k).symm i).1
  have hπ (i : Fin B.length) := hδ ((segmentPosition k).symm i).1
  have hRange (i j : Fin 2) : -1 < (x i - x j).re := by
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hx
    fin_cases i <;> fin_cases j <;> rw [Complex.sub_re]
    · change -1 < (x 0).re - (x 0).re
      linarith
    · exact hlo
    · change -1 < (x 1).re - (x 0).re
      linarith
    · change -1 < (x 1).re - (x 1).re
      linarith
  obtain ⟨T, hT⟩ := realReorder_from_decreasing 1 B π v hπ u (segmentParameter k x) hu (by
    intro ij _
    apply Or.inl
    simp only [singleton_parameter hk x]
    exact hRange ((segmentPosition k).symm ij.1).1 ((segmentPosition k).symm ij.2).1)
  obtain ⟨Q, hQ⟩ := segmentConcatenationQuotient refinementSurjections.1.1 n k δ J x (fun i => (hδ i).1.2) hJ
  exact ⟨HarishChandraPair.coefficientIntertwinersComp T Q, hQ.comp hT.surjective⟩

set_option maxHeartbeats 4000000 in
private theorem realSingletonPairSwap (n k : Fin 2 → ℕ) (δ : ∀ i, Block ℝ (n i + 1))
    (J : Blocks ℝ (segmentBlockShape n k)) (x : Fin 2 → ℂ) (t : Fin 2 → ℝ)
    (hδ : ∀ i, (δ i).IsIrreducibleAdmissible ∧ IsDiscreteSeriesBlock realParameterSystem (δ i) (t i))
    (hJ : ∀ i, IsSegmentQuotient (J i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2))
    (hk : ∀ i, k i = 0) (hx : |(x 0).re - (x 1).re| < 1) :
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
  obtain ⟨Q, hQ⟩ := singletonPairQuotient n k δ J x t hδ hJ hk hx u hu
  have hS := singletonPairQuotient (swapPair n) (swapPair k) (swappedDiscreteBlocks δ)
    J' x' (swapPair t) (fun i => hδ (swapBlocks⁻¹ i)) hJ' (fun i => hk (swapBlocks⁻¹ i))
    (by change |(x 1).re - (x 0).re| < 1; rwa [abs_sub_comm])
  obtain ⟨Q', hQ'⟩ := pairQuotient_relabel n k δ J x swapBlocks (by
    rw [swapBlocks_mul_self]
    exact hS) u hu
  have hRev := singletonPairQuotient n k δ J (fun i => -star (x i)) t hδ hJ hk
    (by
      simp only [Complex.neg_re, Complex.star_def, Complex.conj_re]
      rw [show -(x 0).re - -(x 1).re = -((x 0).re - (x 1).re) by ring, abs_neg]
      exact hx)
  obtain ⟨E, hE⟩ := realCenteredPair_embed_of_reflection n k δ J x hδExist hJ u hu hRev
  have hnz' := realCenteredPair_nontrivial (swapPair n) (swapPair k) (swappedDiscreteBlocks δ) J' x'
    (fun i => hδExist (swapBlocks⁻¹ i)) hJ'
  obtain ⟨hN, hC, hCoeffs, hParams⟩ := inducingData_heq_of_labels (F := ℝ)
    (π := J') (s := x') (π' := permutedBlocks (B := C) swapBlocks J)
    (s' := permutedParameter (B := C) swapBlocks x)
    (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2)) (fun _ => rfl) (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => rfl)
  exact coarseSurjection_of_common_quotients (π := π₀) (s := s₀) hπ₀ hs₀
    (inducedNontrivial_transport hN hC hCoeffs hParams hnz') Q hQ Q' hQ' E hE

set_option maxHeartbeats 4000000 in
theorem realCenteredSingletonSwap_of_lattice (hLat : RealRankTwoLatticeSingletonReverseSwap) :
    CenteredSingletonSegmentReverseSwapFor ℝ realParameterSystem := by
  intro n k δ J x hδ hJ hBand
  choose t ht using fun i => (hδ i).2
  have hδt (i : Fin 2) := And.intro (hδ i).1 (ht i)
  by_cases hoff : RealCenteredPairOffLattice k x t
  · exact realCenteredPairOffLatticeSwap n k δ J x t hδt hJ hoff
  by_cases hTwo : ∃ i, n i = 1
  · by_cases hLen : 0 < k 0 + k 1
    · exact hLat n k δ J x t hδt hJ hTwo hLen hoff hBand
    · have hk (i : Fin 2) : k i = 0 := by
        fin_cases i
        · change k 0 = 0
          omega
        · change k 1 = 0
          omega
      have hx : |(x 0).re - (x 1).re| < 1 := by
        rcases hBand with ⟨_, hle, hgap⟩ | ⟨_, hle, hgap⟩
        · simp [upperEndpoint, hk] at hle hgap
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
        · simp [lowerEndpoint, hk] at hle hgap
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
      exact realSingletonPairSwap n k δ J x t hδt hJ hk hx
  · have hn : n = fun _ => 0 := by
      funext i
      have hb := realDiscreteSeries_rank_le_two (δ i) (ht i)
      have hne : n i ≠ 1 := fun hi => hTwo ⟨i, hi⟩
      omega
    subst n
    have hx := endpointBand_unseparated hBand
    obtain ⟨hreg, hbij⟩ := centeredCharacterSegmentSwapIsomorphism.1 k δ (1 : ℝˣ) x _ rfl J ⟨hδ, hJ⟩ hx
    obtain ⟨P, hP, hPx⟩ := hreg
    let A := P.value x
    have hA : IsNormalizedValue realParameterSystem (1 : ℝˣ)
        (B := segmentBlockShape (fun _ => 0) k) swapBlocks J x A :=
      ⟨P, hP, hPx, rfl⟩
    let E := LinearEquiv.ofBijective A.val (hbij A hA)
    exact ⟨⟨E.symm.toLinearMap, LeviTensor.symm_mem_coefficientIntertwiners E A.property⟩,
      E.symm.surjective⟩

/-- The point assertions over both archimedean fields follow from the real
rank-two singleton swap on the lattice and in the two endpoint bands. -/
def RealCenteredSingletonLatticeReductionStatement : Prop :=
  RealRankTwoLatticeSingletonReverseSwap → DiscreteSeriesSegmentDiagramAtPointStatement

theorem realCenteredSingletonLatticeReduction : RealCenteredSingletonLatticeReductionStatement := by
  intro hLat
  have hReal := centeredSegmentPairQuotientReduction.1
    (centeredSegmentPairSingletonInduction.1 (realCenteredSingletonSwap_of_lattice hLat))
  exact ⟨(discreteSeriesPointEndpointReduction hReal complexDiscreteSeriesEndpointPairIrreducibility).1,
    complexDiscreteSeriesSegmentDiagramAtPoint⟩

end Langlands.NormalizedIntertwining.Archimedean
