import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointBandEndpointRange
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointIntervalImage

/-! # Range of the pair reversal from decreasing fine order -/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean
open private realizes_centered_segmentReversal from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointIntervalImage

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

/-- With the endpoint irreducibility criterion, a pair with unseparated endpoints
has the same reversal range from decreasing fine order and from segment order. -/
def DiscreteSeriesPairRangeFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  DiscreteSeriesEndpointPairIrreducibilityFor F S →
  ∀ (a : Fˣ) (n k : Fin 2 → ℕ) (δ : ∀ i, Block F (n i + 1))
    (x : Fin 2 → ℂ) (u : Equiv.Perm (Fin (∑ i, (k i + 1)))),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ y : ℝ, IsDiscreteSeriesBlock S (δ i) y) →
    ¬ SegmentEndpointsSeparated ((x 0).re - (k 0 : ℝ) / 2) ((x 0).re + (k 0 : ℝ) / 2)
      ((x 1).re - (k 1 : ℝ) / 2) ((x 1).re + (k 1 : ℝ) / 2) →
    Antitone (fun j => (segmentParameter k x (u j)).re) →
    let B := segmentShape n k
    let π := segmentBlocks (n := n) k δ
    let s := segmentParameter k x
    let w := segmentReversal k
    let B₀ := permutedShape B u⁻¹
    let π₀ := permutedBlocks (B := B) u⁻¹ π
    let s₀ := permutedParameter (B := B) u⁻¹ s
    ∀ H D, IsNormalizedValue S a (B := B₀) (w * u) π₀ s₀ H →
      IsNormalizedValue S a (B := B) w π s D → inducedFunctionRange H = inducedFunctionRange D

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

set_option maxHeartbeats 5200000 in
private theorem pairRange_of (hC : DiscreteSeriesNormalizedCocycleFor F S)
    (hS : DiscreteSeriesReversalShuffleImageFor F S)
    (hH : DiscreteSeriesInversionHolomorphyFor F S (Set.Ioi (-1)))
    (hR : DiscreteSeriesSegmentRealizationFor F S) (hQ : SegmentQuotientExistenceFor F S) :
    DiscreteSeriesPairRangeFor F S := by
  intro hI a n k δ x u hδ hx hu B π s w B₀ π₀ s₀ H D hHVal hD
  have hπ (i : Fin B.length) := hδ ((segmentPosition k).symm i).1
  have hπ₀ (i : Fin B₀.length) := hπ (u i)
  obtain ⟨P, hP⟩ := exists_normalizedValue_of_nonnegativeInversions hH (B := B₀) a π₀ hπ₀ u s₀
    (fun p hp => by
      rw [Complex.sub_re, sub_nonneg]
      exact hu ((mem_permutationInversions_iff _ _ _).mp hp).1.le)
  choose J hJ using fun i => hQ (n i + 1) (n i).succ_pos (δ i) (hδ i).1 (hδ i).2 (k i) (-(k i : ℝ) / 2)
  obtain ⟨E, hE, hED⟩ := realizes_centered_segmentReversal hR a n k δ hδ J hJ x
  have hirr := hI n k δ J x hδ hJ hx _ rfl
  have hcompare {p : Equiv.Perm (Fin B.length)} (hp : u * u⁻¹ = p) :
      let B' := permutedShape B p
      let π' := permutedBlocks (B := B) p π
      let s' := permutedParameter (B := B) p s
      ∀ (D' : InducedMap π' s' (permutedBlocks (B := B') w π') (permutedParameter (B := B') w s'))
        (E' : InducedMap (B := segmentBlockShape n k) J x
          (permutedBlocks (B := B') w π') (permutedParameter (B := B') w s')),
        IsNormalizedValue S a (B := B') w π' s' D' →
        Function.Injective E'.val → LinearMap.range E'.val = LinearMap.range D'.val →
        inducedFunctionRange H = inducedFunctionRange D' := by
    intro B' π' s' D' E' hD' hE' hED'
    subst p
    have heq : inducedFunctionRange E' = inducedFunctionRange D' := by
      ext g
      constructor
      · rintro ⟨f, rfl⟩
        have hmem := LinearMap.mem_range_self E'.val f
        rw [hED'] at hmem
        obtain ⟨y, hy⟩ := hmem
        exact ⟨y, congrArg Subtype.val hy⟩
      · rintro ⟨f, rfl⟩
        have hmem := LinearMap.mem_range_self D'.val f
        rw [← hED'] at hmem
        obtain ⟨y, hy⟩ := hmem
        exact ⟨y, congrArg Subtype.val hy⟩
    exact normalizedValue_range_eq_of_reversalShuffle hC hS (B := B₀) (π := π₀)
      (R := u) (σ := w) (τ := u) (W := w) (s := s₀) (U := H)
      hπ₀ rfl hP hD' hP hD' hHVal (Or.inr ⟨segmentBlockShape n k, J, x, E', hE', heq, hirr⟩)
  exact hcompare (mul_inv_cancel u) D E hD hE (hED D hD)

/-- The reversal range comparison for pairs over ℝ and ℂ. -/
def DiscreteSeriesPairRangeStatement : Prop :=
  DiscreteSeriesPairRangeFor ℝ realParameterSystem ∧
  DiscreteSeriesPairRangeFor ℂ complexParameterSystem

theorem discreteSeriesPairRange : DiscreteSeriesPairRangeStatement :=
  ⟨pairRange_of realDiscreteSeriesNormalizedCocycle discreteSeriesReversalShuffleImage.1
      realDiscreteInversionHolomorphy realDiscreteSeriesSegmentRealization realSegmentQuotientExistence,
    pairRange_of ComplexAdjacent.discreteSeriesNormalizedCocycle_complex discreteSeriesReversalShuffleImage.2
      discreteSeriesInversionHalfPlane.1 complexDiscreteSeriesSegmentRealization complexSegmentQuotientExistence⟩

end Langlands.NormalizedIntertwining.Archimedean
