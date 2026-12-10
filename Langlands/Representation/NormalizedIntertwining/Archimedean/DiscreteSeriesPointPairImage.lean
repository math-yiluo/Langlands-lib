import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointBandEndpointRange
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointIntervalImage

/-! # The irreducible image of a pair reversal from a decreasing fine source -/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean
open private realizes_centered_segmentReversal from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointIntervalImage
open private segmentParameter_position from
  Langlands.Representation.NormalizedIntertwining.SegmentDiagramRegularLocus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

private theorem segmentReversal_nonnegativeInversions {m : ℕ} (k : Fin m → ℕ) (μ : Fin m → ℂ)
    (p : Fin (∑ i, (k i + 1)) × Fin (∑ i, (k i + 1)))
    (hp : p ∈ permutationInversions (∑ i, (k i + 1)) (segmentReversal k)) :
    0 ≤ (segmentParameter k μ p.1 - segmentParameter k μ p.2).re := by
  obtain ⟨i, j⟩ := p
  obtain ⟨⟨a, a'⟩, rfl⟩ := (segmentPosition k).surjective i
  obtain ⟨⟨b, b'⟩, rfl⟩ := (segmentPosition k).surjective j
  obtain ⟨rfl, hab⟩ := (mem_segmentReversal_inversions_positions k a b a' b').mp hp
  rw [segmentParameter_position, segmentParameter_position]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
  have hle : (a'.val : ℝ) ≤ b'.val := by exact_mod_cast hab.le
  linarith

set_option maxHeartbeats 3200000 in
private theorem hasIrreducibleImage_of_restoringShuffle
    (hC : DiscreteSeriesNormalizedCocycleFor F S) (hS : DiscreteSeriesReversalShuffleImageFor F S)
    {a : Fˣ} {N : ℕ} {B C : BlockShape N} {δ : Blocks F B} {J : Blocks F C}
    {t : Fin B.length → ℂ} {z : Fin C.length → ℂ}
    {u w : Equiv.Perm (Fin B.length)}
    (hδ : ∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (δ i) x) :
    let B₀ := permutedShape B u⁻¹
    let δ₀ := permutedBlocks (B := B) u⁻¹ δ
    let t₀ := permutedParameter (B := B) u⁻¹ t
    ∀ (P : InducedMap δ₀ t₀ (permutedBlocks (B := B₀) u δ₀) (permutedParameter (B := B₀) u t₀))
      (H : InducedMap δ₀ t₀ (permutedBlocks (B := B₀) (w * u) δ₀)
        (permutedParameter (B := B₀) (w * u) t₀)),
      IsNormalizedValue S a (B := B₀) u δ₀ t₀ P →
      IsNormalizedValue S a (B := B₀) (w * u) δ₀ t₀ H →
      ∀ {p : Equiv.Perm (Fin B.length)}, u * u⁻¹ = p →
      let B' := permutedShape B p
      let δ' := permutedBlocks (B := B) p δ
      let t' := permutedParameter (B := B) p t
      ∀ (D : InducedMap δ' t' (permutedBlocks (B := B') w δ') (permutedParameter (B := B') w t'))
        (E : InducedMap J z (permutedBlocks (B := B') w δ') (permutedParameter (B := B') w t')),
        IsNormalizedValue S a (B := B') w δ' t' D →
        Function.Injective E.1 → LinearMap.range E.1 = LinearMap.range D.1 →
        IsIrreducibleGKModule (inducedRep J z) (inducedLie J z) →
        HasIrreducibleImage (inducedRep δ₀ t₀) (inducedLie δ₀ t₀) H.1 := by
  intro B₀ δ₀ t₀ P H hP hH p hp B' δ' t' D E hD hE hED hJ
  subst p
  have hδ₀ (i : Fin B₀.length) := hδ (u i)
  have hEQ : inducedFunctionRange E = inducedFunctionRange D := by
    ext g
    constructor
    · rintro ⟨f, rfl⟩
      have hmem := LinearMap.mem_range_self E.1 f
      rw [hED] at hmem
      obtain ⟨y, hy⟩ := hmem
      exact ⟨y, congrArg Subtype.val hy⟩
    · rintro ⟨f, rfl⟩
      have hmem := LinearMap.mem_range_self D.1 f
      rw [← hED] at hmem
      obtain ⟨y, hy⟩ := hmem
      exact ⟨y, congrArg Subtype.val hy⟩
  have hHD : inducedFunctionRange H = inducedFunctionRange D :=
    normalizedValue_range_eq_of_reversalShuffle hC hS hδ₀ rfl hP hD hP hD hH
      (Or.inr ⟨C, J, z, E, hE, hEQ, hJ⟩)
  have heq : LinearMap.range E.1 = LinearMap.range H.1 := le_antisymm
    (range_le_of_inducedFunctionRange_subset (hEQ.trans hHD.symm).le)
    (range_le_of_inducedFunctionRange_subset (hHD.trans hEQ.symm).le)
  exact hasIrreducibleImage_of_isIsomorphicToRange H.2 hJ ⟨E.1, E.2, hE, heq⟩

/-- Under the endpoint irreducibility criterion, a pair reversal following a shuffle
out of decreasing fine order has irreducible image when the endpoints are unseparated. -/
def DiscreteSeriesPairImageFor (F : Type) [RCLike F] [MeasurableSpace F]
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
    let B₀ := permutedShape B u⁻¹
    let π₀ := permutedBlocks (B := B) u⁻¹ π
    let s₀ := permutedParameter (B := B) u⁻¹ s
    ∀ H, IsNormalizedValue S a (B := B₀) (segmentReversal k * u) π₀ s₀ H →
      HasIrreducibleImage (inducedRep π₀ s₀) (inducedLie π₀ s₀) H.1

set_option maxHeartbeats 5200000 in
private theorem pairImage
    (hC : DiscreteSeriesNormalizedCocycleFor F S) (hS : DiscreteSeriesReversalShuffleImageFor F S)
    (hH : DiscreteSeriesInversionHolomorphyFor F S (Set.Ioi (-1)))
    (hR : DiscreteSeriesSegmentRealizationFor F S) (hQ : SegmentQuotientExistenceFor F S) :
    DiscreteSeriesPairImageFor F S := by
  intro hI a n k δ x u hδ hx hu B π s B₀ π₀ s₀ H hHVal
  let w := segmentReversal k
  have hπ (i : Fin B.length) := hδ ((segmentPosition k).symm i).1
  have hπ₀ (i : Fin B₀.length) := hπ (u i)
  obtain ⟨P, hP⟩ := exists_normalizedValue_of_nonnegativeInversions hH (B := B₀) a π₀ hπ₀ u s₀
    (fun p hp => by
      rw [Complex.sub_re, sub_nonneg]
      exact hu ((mem_permutationInversions_iff _ _ _).mp hp).1.le)
  obtain ⟨D, hD⟩ := exists_normalizedValue_of_nonnegativeInversions hH (B := B) a π hπ w s
    (segmentReversal_nonnegativeInversions k x)
  have hJ' (i : Fin 2) :=
    hQ (n i + 1) (n i).succ_pos (δ i) (hδ i).1 (hδ i).2 (k i) (-(k i : ℝ) / 2)
  choose J hJ using hJ'
  obtain ⟨E, hE, hED⟩ := realizes_centered_segmentReversal hR a n k δ hδ J hJ x
  have hirr := hI n k δ J x hδ hJ hx _ rfl
  exact hasIrreducibleImage_of_restoringShuffle hC hS (B := B) (t := s) (δ := π)
    (u := u) (w := w) hπ P H hP hHVal (mul_inv_cancel u) D E hD hE (hED D hD) hirr

/-- The irreducible-image comparison for pairs over `ℝ` and `ℂ`. -/
def DiscreteSeriesPairImageStatement : Prop :=
  DiscreteSeriesPairImageFor ℝ realParameterSystem ∧
    DiscreteSeriesPairImageFor ℂ complexParameterSystem

theorem discreteSeriesPairImage : DiscreteSeriesPairImageStatement :=
  ⟨pairImage realDiscreteSeriesNormalizedCocycle discreteSeriesReversalShuffleImage.1
      realDiscreteInversionHolomorphy realDiscreteSeriesSegmentRealization realSegmentQuotientExistence,
    pairImage ComplexAdjacent.discreteSeriesNormalizedCocycle_complex discreteSeriesReversalShuffleImage.2
      discreteSeriesInversionHalfPlane.1 complexDiscreteSeriesSegmentRealization complexSegmentQuotientExistence⟩

end Langlands.NormalizedIntertwining.Archimedean
