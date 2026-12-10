import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointPairImage
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointPairKernel
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointPairRange
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSegmentReindexing

/-! # Kernels and ranges of pair reversals in both segment orders -/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean
open private value_eq_of_finFunction_heq from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointBandEndpointRange

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

private def PairRangeAndImage (S : ParameterSystem F) (a : Fˣ) {N : ℕ} (B : BlockShape N)
    (π : Blocks F B) (s : Fin B.length → ℂ) (u w : Equiv.Perm (Fin B.length)) : Prop :=
  let C := permutedShape B u⁻¹
  let δ := permutedBlocks (B := B) u⁻¹ π
  let t := permutedParameter (B := B) u⁻¹ s
  ∀ H D, IsNormalizedValue S a (B := C) (w * u) δ t H → IsNormalizedValue S a (B := B) w π s D →
    inducedFunctionRange H = inducedFunctionRange D ∧
      HasIrreducibleImage (inducedRep δ t) (inducedLie δ t) H.val

private theorem pairRangeAndImage_relabel {a : Fˣ} {N N' : ℕ} {B : BlockShape N} {B' : BlockShape N'}
    {π : Blocks F B} {π' : Blocks F B'} {s : Fin B.length → ℂ} {s' : Fin B'.length → ℂ}
    {u w : Equiv.Perm (Fin B.length)} {u' w' : Equiv.Perm (Fin B'.length)}
    (hN : N' = N) (hB : HEq B' B) (hπ : HEq π' π) (hs : HEq s' s) (hu : HEq u' u) (hw : HEq w' w)
    (h : PairRangeAndImage S a B' π' s' u' w') : PairRangeAndImage S a B π s u w := by
  subst N'
  cases hB
  cases hπ
  cases hs
  cases hu
  cases hw
  exact h

private theorem unseparated_reindex (k : Fin 2 → ℕ) (x : Fin 2 → ℂ) (τ : Equiv.Perm (Fin 2))
    (hx : ¬ SegmentEndpointsSeparated ((x 0).re - (k 0 : ℝ) / 2) ((x 0).re + (k 0 : ℝ) / 2)
      ((x 1).re - (k 1 : ℝ) / 2) ((x 1).re + (k 1 : ℝ) / 2)) :
    ¬ SegmentEndpointsSeparated ((x (τ 0)).re - (k (τ 0) : ℝ) / 2) ((x (τ 0)).re + (k (τ 0) : ℝ) / 2)
      ((x (τ 1)).re - (k (τ 1) : ℝ) / 2) ((x (τ 1)).re + (k (τ 1) : ℝ) / 2) := by
  have hne : τ 0 ≠ τ 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (τ.injective h)
  have hcases : ∀ i j : Fin 2, i ≠ j → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by decide
  rcases hcases _ _ hne with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · simpa only [h0, h1] using hx
  · simpa only [h0, h1, SegmentEndpointsSeparated, or_comm] using hx

set_option maxHeartbeats 3200000 in
private theorem pairRangeAndImage_of
    (hRange : DiscreteSeriesPairRangeFor F S) (hImage : DiscreteSeriesPairImageFor F S)
    (hI : DiscreteSeriesEndpointPairIrreducibilityFor F S)
    (a : Fˣ) (n k : Fin 2 → ℕ) (δ : ∀ i, Block F (n i + 1)) (x : Fin 2 → ℂ)
    (u : Equiv.Perm (Fin (∑ i, (k i + 1))))
    (hδ : ∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ y : ℝ, IsDiscreteSeriesBlock S (δ i) y)
    (hx : ¬ SegmentEndpointsSeparated ((x 0).re - (k 0 : ℝ) / 2) ((x 0).re + (k 0 : ℝ) / 2)
      ((x 1).re - (k 1 : ℝ) / 2) ((x 1).re + (k 1 : ℝ) / 2))
    (hu : Antitone (fun j => (segmentParameter k x (u j)).re)) :
    PairRangeAndImage S a (segmentShape n k) (segmentBlocks (n := n) k δ)
      (segmentParameter k x) u (segmentReversal k) := by
  intro H D hH hD
  exact ⟨hRange hI a n k δ x u hδ hx hu H D hH hD,
    hImage hI a n k δ x u hδ hx hu H hH⟩

set_option maxHeartbeats 3200000 in
private theorem pairRangeAndImage_reindex
    (hRange : DiscreteSeriesPairRangeFor F S) (hImage : DiscreteSeriesPairImageFor F S)
    (hI : DiscreteSeriesEndpointPairIrreducibilityFor F S)
    (a : Fˣ) (n k : Fin 2 → ℕ) (δ : ∀ i, Block F (n i + 1)) (x : Fin 2 → ℂ)
    (τ : Equiv.Perm (Fin 2)) (u : Equiv.Perm (Fin (∑ i, (k i + 1))))
    (hδ : ∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ y : ℝ, IsDiscreteSeriesBlock S (δ i) y)
    (hx : ¬ SegmentEndpointsSeparated ((x 0).re - (k 0 : ℝ) / 2) ((x 0).re + (k 0 : ℝ) / 2)
      ((x 1).re - (k 1 : ℝ) / 2) ((x 1).re + (k 1 : ℝ) / 2))
    (hu : Antitone (fun j => (segmentParameter k x (u j)).re)) :
    let c := segmentReindexPermutation k τ
    let B := segmentShape n k
    let π := segmentBlocks (n := n) k δ
    let s := segmentParameter k x
    PairRangeAndImage S a (permutedShape B c) (permutedBlocks (B := B) c π)
      (permutedParameter (B := B) c s) (c * u) (c * segmentReversal k * c⁻¹) := by
  intro c B π s
  let n' := n ∘ τ
  let k' := k ∘ τ
  let x' := x ∘ τ
  let e : Fin (∑ i, (k' i + 1)) ≃ Fin (∑ i, (k i + 1)) :=
    finCongr (segmentReindexLength k τ)
  let u' : Equiv.Perm (Fin (∑ i, (k' i + 1))) := (e.trans (c * u)).trans e.symm
  obtain ⟨hB, hπ, hs⟩ := segmentReindexPermutation_inducingData k τ n δ x
  have hN : ∑ i, (k' i + 1) * (n' i + 1) = ∑ i, (k i + 1) * (n i + 1) :=
    Fintype.sum_equiv τ _ _ (fun _ => rfl)
  have hu' : HEq u' (c * u) :=
    finPermutation_heq_of_val (segmentReindexLength k τ) fun j => rfl
  have hparam (j : Fin (∑ i, (k' i + 1))) : segmentParameter k' x' (u' j) = s (u (e j)) := by
    calc
      _ = permutedParameter (B := B) c s (c (u (e j))) :=
        value_eq_of_finFunction_heq (segmentReindexLength k τ) hs.symm rfl
      _ = _ := congrArg s (c.symm_apply_apply _)
  have hsorted : Antitone (fun j => (segmentParameter k' x' (u' j)).re) := by
    intro j j' hj
    change (segmentParameter k' x' (u' j')).re ≤ (segmentParameter k' x' (u' j)).re
    rw [hparam, hparam]
    exact hu hj
  have hx' := unseparated_reindex k x τ hx
  have hδ' (i : Fin 2) := hδ (τ i)
  have hNew := pairRangeAndImage_of hRange hImage hI a n' k' (fun i => δ (τ i)) x' u' hδ' hx' hsorted
  exact pairRangeAndImage_relabel hN hB.symm hπ.symm hs.symm hu' (segmentReindexPermutation_reversal k τ) hNew

set_option maxHeartbeats 3200000 in
private theorem pairRangeAndImage_of_sourceProduct_eq
    {a : Fˣ} {N : ℕ} {B : BlockShape N} {π : Blocks F B} {s : Fin B.length → ℂ}
    {c v w p z : Equiv.Perm (Fin B.length)} (hp : v⁻¹ * c = p) (hz : w * v = z)
    (h : PairRangeAndImage S a (permutedShape B c) (permutedBlocks (B := B) c π)
      (permutedParameter (B := B) c s) v w) :
    let C := permutedShape B c
    let π' := permutedBlocks (B := B) c π
    let s' := permutedParameter (B := B) c s
    let B₀ := permutedShape B p
    let π₀ := permutedBlocks (B := B) p π
    let s₀ := permutedParameter (B := B) p s
    ∀ H D, IsNormalizedValue S a (B := B₀) z π₀ s₀ H → IsNormalizedValue S a (B := C) w π' s' D →
      inducedFunctionRange H = inducedFunctionRange D ∧
        HasIrreducibleImage (inducedRep π₀ s₀) (inducedLie π₀ s₀) H.val := by
  subst p z
  intro C π' s' B₀ π₀ s₀ H D hH hD
  exact h H D hH hD

set_option maxHeartbeats 3200000 in
/-- The locally reordered pair has the same equality with its consecutive reversal
range, and the maps to the two reversal targets have equal kernels. -/
def DiscreteSeriesReindexedPairFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  DiscreteSeriesEndpointPairIrreducibilityFor F S →
  ∀ (a : Fˣ) (n k : Fin 2 → ℕ) (δ : ∀ i, Block F (n i + 1)) (x : Fin 2 → ℂ)
    (τ : Equiv.Perm (Fin 2)) (u : Equiv.Perm (Fin (∑ i, (k i + 1)))),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ y : ℝ, IsDiscreteSeriesBlock S (δ i) y) →
    ¬ SegmentEndpointsSeparated ((x 0).re - (k 0 : ℝ) / 2) ((x 0).re + (k 0 : ℝ) / 2)
      ((x 1).re - (k 1 : ℝ) / 2) ((x 1).re + (k 1 : ℝ) / 2) →
    Antitone (fun j => (segmentParameter k x (u j)).re) →
    let B := segmentShape n k
    let π := segmentBlocks (n := n) k δ
    let s := segmentParameter k x
    let w := segmentReversal k
    let c := segmentReindexPermutation k τ
    let B₀ := permutedShape B u⁻¹
    let π₀ := permutedBlocks (B := B) u⁻¹ π
    let s₀ := permutedParameter (B := B) u⁻¹ s
    let B' := permutedShape B c
    let π' := permutedBlocks (B := B) c π
    let s' := permutedParameter (B := B) c s
    ∀ H K D E, IsNormalizedValue S a (B := B₀) (w * u) π₀ s₀ H →
      IsNormalizedValue S a (B := B₀) ((c * w) * u) π₀ s₀ K →
      IsNormalizedValue S a (B := B) w π s D →
      IsNormalizedValue S a (B := B') (c * w * c⁻¹) π' s' E →
      inducedFunctionRange H = inducedFunctionRange D ∧ inducedFunctionRange K = inducedFunctionRange E ∧
        LinearMap.ker H.val = LinearMap.ker K.val

set_option maxHeartbeats 4100000 in
set_option maxRecDepth 2000 in
private theorem reindexedPair
    (hRange : DiscreteSeriesPairRangeFor F S) (hImage : DiscreteSeriesPairImageFor F S)
    (hKernel : DiscreteSeriesStandardKernelFor F S) : DiscreteSeriesReindexedPairFor F S := by
  intro hI a n k δ x τ u hδ hx hu B π s w c B₀ π₀ s₀ B' π' s' H K D E hH hK hD hE
  have hc := pairRangeAndImage_reindex hRange hImage hI a n k δ x τ u hδ hx hu
  have hsrc : (c * u)⁻¹ * c = u⁻¹ := by simp [mul_inv_rev, mul_assoc]
  have hperm : (c * w * c⁻¹) * (c * u) = (c * w) * u := by simp [mul_assoc]
  obtain ⟨hKE, hKImage⟩ := pairRangeAndImage_of_sourceProduct_eq
    (B := B) (π := π) (s := s) hsrc hperm hc K E hK hE
  obtain ⟨hHD, hHImage⟩ := (pairRangeAndImage_of hRange hImage hI a n k δ x u hδ hx hu) H D hH hD
  have hπ₀ (j : Fin B₀.length) : (π₀ j).IsIrreducibleAdmissible ∧ ∃ y : ℝ, IsDiscreteSeriesBlock S (π₀ j) y :=
    hδ ((segmentPosition k).symm (u j)).1
  exact ⟨hHD, hKE, hKernel _ B₀ π₀ hπ₀ s₀ hu H K hHImage hKImage⟩

/-- Range and kernel comparisons for both orders of an archimedean pair. -/
def DiscreteSeriesReindexedPairStatement : Prop :=
  DiscreteSeriesReindexedPairFor ℝ realParameterSystem ∧
  DiscreteSeriesReindexedPairFor ℂ complexParameterSystem

theorem discreteSeriesReindexedPair : DiscreteSeriesReindexedPairStatement :=
  ⟨reindexedPair discreteSeriesPairRange.1 discreteSeriesPairImage.1 discreteSeriesStandardKernel.1,
    reindexedPair discreteSeriesPairRange.2 discreteSeriesPairImage.2 discreteSeriesStandardKernel.2⟩

end Langlands.NormalizedIntertwining.Archimedean
