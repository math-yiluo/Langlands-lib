import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexCenteredSegmentPair

/-! # Reduction of the real centered segment swap to pairs with a rank-two block -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (swapBlocks)
open private UnseparatedPair from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairInduction

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The swapped real centered product surjects onto the original one for
  unseparated endpoints when at least one of the discrete-series blocks has rank two. -/
def RealRankTwoCenteredSegmentPairReverseSwap : Prop :=
  ∀ (n k : Fin 2 → ℕ) (δ : ∀ i, Block ℝ (n i + 1))
    (J : Blocks ℝ (segmentBlockShape n k)) (x : Fin 2 → ℂ),
    (∃ i, n i = 1) →
    (∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ t : ℝ,
      IsDiscreteSeriesBlock realParameterSystem (δ i) t) →
    (∀ i, IsSegmentQuotient (J i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2)) →
    UnseparatedPair k x →
    ∃ T : InducedMap (permutedBlocks (B := segmentBlockShape n k) swapBlocks J)
        (permutedParameter (B := segmentBlockShape n k) swapBlocks x) J x,
      Function.Surjective T.1

private theorem realDiscreteSeries_rank_le_two {d : ℕ} (δ : Block ℝ d) {t : ℝ}
    (hδ : IsDiscreteSeriesBlock realParameterSystem δ t) : d ≤ 2 := by
  obtain ⟨p, hp, _⟩ := hδ
  change IsRealLanglandsParameter δ [p] at hp
  have hrank := hp.1
  rw [RealCartanBlockLayout.realRank_singleton] at hrank
  cases p <;> simp [RealBlock.rank] at hrank <;> omega

private theorem realCenteredSegmentPairReverseSwap_of_rankTwo
    (hTwo : RealRankTwoCenteredSegmentPairReverseSwap) :
    CenteredSegmentPairReverseSwapFor ℝ realParameterSystem := by
  intro n k δ J x hδ hJ hx
  by_cases h : ∃ i, n i = 1
  · exact hTwo n k δ J x h hδ hJ hx
  have hn : n = fun _ => 0 := by
    funext i
    obtain ⟨t, ht⟩ := (hδ i).2
    have hb := realDiscreteSeries_rank_le_two (δ i) ht
    have hne : n i ≠ 1 := fun hi => h ⟨i, hi⟩
    omega
  subst n
  obtain ⟨hreg, hbij⟩ := centeredCharacterSegmentSwapIsomorphism.1 k δ (1 : ℝˣ) x _ rfl J
    ⟨hδ, hJ⟩ hx
  obtain ⟨P, hP, hPx⟩ := hreg
  let A := P.value x
  have hA : IsNormalizedValue realParameterSystem (1 : ℝˣ)
      (B := segmentBlockShape (fun _ => 0) k) swapBlocks J x A :=
    ⟨P, hP, hPx, rfl⟩
  let E := LinearEquiv.ofBijective A.val (hbij A hA)
  exact ⟨⟨E.symm.toLinearMap, LeviTensor.symm_mem_coefficientIntertwiners E A.property⟩,
    E.symm.surjective⟩

/-- The point assertions over both archimedean fields follow from the real
  centered reverse swap for pairs involving a rank-two discrete series. -/
def RealCenteredSegmentPairReductionStatement : Prop :=
  RealRankTwoCenteredSegmentPairReverseSwap → DiscreteSeriesSegmentDiagramAtPointStatement

theorem realCenteredSegmentPairReduction : RealCenteredSegmentPairReductionStatement := by
  intro hTwo
  have hReal := centeredSegmentPairQuotientReduction.1
    (centeredSegmentPairInduction.1 (realCenteredSegmentPairReverseSwap_of_rankTwo hTwo))
  exact ⟨(discreteSeriesPointEndpointReduction hReal complexDiscreteSeriesEndpointPairIrreducibility).1,
    complexDiscreteSeriesSegmentDiagramAtPoint⟩

end Langlands.NormalizedIntertwining.Archimedean
