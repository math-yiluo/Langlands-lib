import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointGroupedLocal
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointInternalKernel
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSpectatorShuffle

/-! # Ranges and kernels after flattening an adjacent segment exchange -/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric
open private InternalNormalizedMap from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointInternalKernel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F]

private abbrev InternalValue [MeasurableSpace F] {N : ℕ} {B : BlockShape N} {R : BlockRefinement B}
    (S : ParameterSystem F) (a : Fˣ) (σ : ∀ i, Equiv.Perm (Fin (R i).length))
    (δ : ∀ i, Blocks F (R i)) (s : Fin B.length → ℂ) (v : ∀ i, Fin (R i).length → ℂ)
    (A : InternalNormalizedMap σ δ s v) : Prop :=
  IsNormalizedValue S a (internalRefinementPermutation B R σ) (flattenedBlocks δ)
    (complexRefinedParameter B R v s) A

private abbrev LocalValues [MeasurableSpace F] {N : ℕ} {B : BlockShape N} {R : BlockRefinement B}
    (S : ParameterSystem F) (a : Fˣ) (σ : ∀ i, Equiv.Perm (Fin (R i).length))
    (δ : ∀ i, Blocks F (R i)) (v : ∀ i, Fin (R i).length → ℂ)
    (P : ∀ i, InternalRefinementMap σ δ v i) : Prop :=
  ∀ i, IsNormalizedValue S a (σ i) (δ i) (v i) (P i)

private noncomputable def internalTarget {N : ℕ} (B : BlockShape N) (R : BlockRefinement B)
    (δ : ∀ i, Blocks F (R i)) (s : Fin B.length → ℂ) (v : ∀ i, Fin (R i).length → ℂ)
    (p : ∀ i, Equiv.Perm (Fin (R i).length)) : Submodule ℂ (GeneralLinear N F → ℂ) :=
  inducedKFinite (flattenedBlocks (B := B) (S := blockDiagonalRefinement B R p)
      (fun i => permutedBlocks (p i) (δ i)))
    (complexRefinedParameter B (blockDiagonalRefinement B R p) (fun i => permutedParameter (p i) (v i)) s)

private theorem flattenedTarget_eq {N : ℕ} (B : BlockShape N) {T T' : BlockRefinement B}
    {δ : ∀ i, Blocks F (T i)} {δ' : ∀ i, Blocks F (T' i)}
    {v : ∀ i, Fin (T i).length → ℂ} {v' : ∀ i, Fin (T' i).length → ℂ}
    (s : Fin B.length → ℂ) (hT : T = T') (hδ : HEq δ δ') (hv : HEq v v') :
    inducedKFinite (flattenedBlocks δ) (complexRefinedParameter B T v s) =
      inducedKFinite (flattenedBlocks δ') (complexRefinedParameter B T' v' s) := by
  cases hT
  cases hδ
  cases hv
  rfl

set_option maxHeartbeats 3200000 in
private theorem internalTarget_comp {N : ℕ} (B : BlockShape N) (R : BlockRefinement B)
    (δ : ∀ i, Blocks F (R i)) (s : Fin B.length → ℂ) (v : ∀ i, Fin (R i).length → ℂ)
    (p w : ∀ i, Equiv.Perm (Fin (R i).length)) :
    internalTarget B (blockDiagonalRefinement B R p) (fun i => permutedBlocks (p i) (δ i)) s
      (fun i => permutedParameter (p i) (v i)) w =
    internalTarget B R δ s v (fun i => w i * p i) := by
  unfold internalTarget
  exact flattenedTarget_eq B s rfl HEq.rfl HEq.rfl

set_option maxHeartbeats 2200000 in
private theorem internalTarget_eq_of_product {N : ℕ} (B : BlockShape N) (R : BlockRefinement B)
    (δ : ∀ i, Blocks F (R i)) (s : Fin B.length → ℂ) (v : ∀ i, Fin (R i).length → ℂ)
    (p q w z : ∀ i, Equiv.Perm (Fin (R i).length)) (h : ∀ i, w i * p i = z i * q i) :
    internalTarget B (blockDiagonalRefinement B R p) (fun i => permutedBlocks (p i) (δ i)) s
      (fun i => permutedParameter (p i) (v i)) w =
    internalTarget B (blockDiagonalRefinement B R q) (fun i => permutedBlocks (q i) (δ i)) s
      (fun i => permutedParameter (q i) (v i)) z := by
  rw [internalTarget_comp B R δ s v p w, internalTarget_comp B R δ s v q z, funext h]

variable [MeasurableSpace F] {S : ParameterSystem F}

set_option maxHeartbeats 2800000 in
/-- On the refinement sorted in each group, compare the two internal values
ending in a reversal, with the original and the reindexed reversal values. -/
def GroupedRangeComparison (S : ParameterSystem F) (a : Fˣ) {N : ℕ}
    (B : BlockShape N) (R : BlockRefinement B) (π : ∀ i, Blocks F (R i))
    (v : ∀ i, Fin (R i).length → ℂ) (c w : ∀ i, Equiv.Perm (Fin (R i).length)) : Prop :=
    let C := blockDiagonalRefinement B R c
    let γ := fun i => permutedBlocks (B := R i) (c i) (π i)
    let y := fun i => permutedParameter (B := R i) (c i) (v i)
    let e : ∀ i, Equiv.Perm (Fin (C i).length) := fun i => c i * w i * (c i)⁻¹
    let q := groupedDecreasingOrder B R v
    let T := blockDiagonalRefinement B R (fun i => (q i)⁻¹)
    let ε := fun i => permutedBlocks (B := R i) (q i)⁻¹ (π i)
    let z := fun i => permutedParameter (B := R i) (q i)⁻¹ (v i)
    let σ : ∀ i, Equiv.Perm (Fin (T i).length) := fun i => w i * q i
    let τ : ∀ i, Equiv.Perm (Fin (T i).length) := fun i => (c i * w i) * q i
    ∀ (D : InternalNormalizedMap (R := R) w π 0 v)
      (E : InternalNormalizedMap (R := C) e γ 0 y)
      (P : ∀ i, InternalRefinementMap (R := R) w π v i)
      (Q : ∀ i, InternalRefinementMap (R := C) e γ y i),
      InternalValue (R := R) S a w π 0 v D →
      InternalValue (R := C) S a e γ 0 y E →
      LocalValues (R := R) S a w π v P →
      LocalValues (R := C) S a e γ y Q →
      ∃ (H : InternalNormalizedMap (R := T) σ ε 0 z)
        (K : InternalNormalizedMap (R := T) τ ε 0 z),
        InternalValue (R := T) S a σ ε 0 z H ∧ InternalValue (R := T) S a τ ε 0 z K ∧
        inducedFunctionRange H = inducedFunctionRange D ∧ inducedFunctionRange K = inducedFunctionRange E ∧
        LinearMap.ker H.val = LinearMap.ker K.val

set_option maxHeartbeats 2400000 in
private def GroupedInnerComparison (S : ParameterSystem F) (a : Fˣ) {N : ℕ}
    (B : BlockShape N) (π : Blocks F B) (v : Fin B.length → ℂ)
    (c w q : Equiv.Perm (Fin B.length)) : Prop :=
  let C := permutedShape B c
  let γ := permutedBlocks (B := B) c π
  let y := permutedParameter (B := B) c v
  let e := c * w * c⁻¹
  let T := permutedShape B q⁻¹
  let ε := permutedBlocks (B := B) q⁻¹ π
  let z := permutedParameter (B := B) q⁻¹ v
  let σ := w * q
  let τ := (c * w) * q
  ∀ H K D E,
    IsNormalizedValue S a (B := T) σ ε z H → IsNormalizedValue S a (B := T) τ ε z K →
    IsNormalizedValue S a (B := B) w π v D → IsNormalizedValue S a (B := C) e γ y E →
    inducedFunctionRange H = inducedFunctionRange D ∧ inducedFunctionRange K = inducedFunctionRange E ∧
      LinearMap.ker H.val = LinearMap.ker K.val

set_option maxHeartbeats 4500000 in
private theorem groupedInnerComparison_of_segment
    (a : Fˣ) {r : ℕ} (n k : Fin r → ℕ) (δ : ∀ i, Block F (n i + 1)) (x : Fin r → ℂ)
    (c q : Equiv.Perm (Fin (∑ i, (k i + 1))))
    (hLocal : LocalReversalComparison S a n k δ x c q) :
    GroupedInnerComparison S a (segmentShape n k) (segmentBlocks (n := n) k δ) (segmentParameter k x)
      c (segmentReversal k) q :=
  hLocal

set_option maxHeartbeats 6200000 in
private theorem groupedRange_of_inner
    (hSort : DiscreteSeriesGroupedSortingFor F S)
    (hKernel : DiscreteSeriesInternalNormalizedKernelFor F S)
    (hSlice : DiscreteSeriesSpectatorShuffleFor F S)
    (a : Fˣ) {N : ℕ} (B : BlockShape N) (R : BlockRefinement B) (π : ∀ i, Blocks F (R i))
    (v : ∀ i, Fin (R i).length → ℂ) (c w : ∀ i, Equiv.Perm (Fin (R i).length))
    (hπ : ∀ i j, ((π i) j).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S ((π i) j) x)
    (hCompare : ∀ i, GroupedInnerComparison S a (R i) (π i) (v i) (c i) (w i)
      (groupedDecreasingOrder B R v i)) : GroupedRangeComparison S a B R π v c w := by
  unfold GroupedRangeComparison
  intro C γ y e q T ε z σ τ D E P Q hD hE hP hQ
  have hγ (i : Fin B.length) (j : Fin (C i).length) := hπ i ((c i)⁻¹ j)
  obtain ⟨hε, hExist, _⟩ := hSort a _ B R π hπ 0 v
  obtain ⟨⟨H, hH⟩, A, hA⟩ := hExist σ
  obtain ⟨⟨K, hK⟩, J, hJ⟩ := hExist τ
  have hComparison (i : Fin B.length) :=
    hCompare i (A i) (J i) (P i) (Q i) (hA i) (hJ i) (hP i) (hQ i)
  have hTargetH := internalTarget_eq_of_product B R π 0 v (fun i => (q i)⁻¹) (fun _ => 1)
    (fun i => w i * q i) w (fun i => by simp [mul_assoc])
  have hTargetK := internalTarget_eq_of_product B R π 0 v (fun i => (q i)⁻¹) c
    (fun i => (c i * w i) * q i) e (fun i => by
      change (c i * w i * q i) * (q i)⁻¹ = (c i * w i * (c i)⁻¹) * c i
      simp [mul_assoc])
  have hHD := hSlice a _ B T R σ w ε π hε hπ 0 z v H D A P hH hD hA hP
    hTargetH (fun i => (hComparison i).1)
  have hKE := hSlice a _ B T C τ e ε γ hε hγ 0 z y K E J Q hK hE hJ hQ
    hTargetK (fun i => (hComparison i).2.1)
  exact ⟨H, K, hH, hK, hHD, hKE, hKernel a _ B T ε hε 0 z σ τ H K A J hH hK hA hJ
    (fun i => (hComparison i).2.2)⟩

set_option maxHeartbeats 3500000 in
/-- For an adjacent exchange of segments with unseparated endpoints, the
groupwise decreasing fine source has two internal values with equal kernels.
Each range agrees with the reversal range in the corresponding segment order. -/
def DiscreteSeriesGroupedRangeFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  DiscreteSeriesEndpointPairIrreducibilityFor F S →
  ∀ (a : Fˣ) (m start : ℕ) (h : start + (1 + 1) ≤ m)
    (n k : Fin m → ℕ) (δ : ∀ i, Block F (n i + 1)) (x : Fin m → ℂ),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ y : ℝ, IsDiscreteSeriesBlock S (δ i) y) →
    (let i : Fin m := ⟨start, by omega⟩; let j : Fin m := ⟨start + 1, by omega⟩
      ¬ SegmentEndpointsSeparated ((x i).re - (k i : ℝ) / 2) ((x i).re + (k i : ℝ) / 2)
        ((x j).re - (k j : ℝ) / 2) ((x j).re + (k j : ℝ) / 2)) →
    let B := groupedSegmentShape n k h
    let R := groupedSegmentRefinement n k h
    let c : ∀ i, Equiv.Perm (Fin (R i).length) := fun i =>
      segmentReindexPermutation (k ∘ groupedSegmentIndex n k h i) (groupedAdjacentSegmentOrder h n k i)
    GroupedRangeComparison S a B R (groupedSegmentBlocks n k h δ)
      (groupedSegmentParameter n k h x) c (groupedSegmentReversal n k h)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 1800 in
private theorem groupedRange
    (hLocal : DiscreteSeriesGroupedLocalFor F S) (hSort : DiscreteSeriesGroupedSortingFor F S)
    (hKernel : DiscreteSeriesInternalNormalizedKernelFor F S)
    (hSlice : DiscreteSeriesSpectatorShuffleFor F S) : DiscreteSeriesGroupedRangeFor F S := by
  intro hI a m start h n k δ x hδ hx B R c
  refine groupedRange_of_inner hSort hKernel hSlice a B R
    (groupedSegmentBlocks n k h δ) (groupedSegmentParameter n k h x)
    c (groupedSegmentReversal n k h) ?_ ?_
  · intro i j
    exact hδ (groupedSegmentIndex n k h i ((segmentPosition (k ∘ groupedSegmentIndex n k h i)).symm j).1)
  · intro i
    let g := groupedSegmentIndex n k h i
    exact groupedInnerComparison_of_segment a (n ∘ g) (k ∘ g) (fun j => δ (g j)) (x ∘ g)
      (c i) (groupedDecreasingOrder B R (groupedSegmentParameter n k h x) i)
      (hLocal hI a m start h n k δ x hδ hx i)

/-- The flattened comparison over both archimedean fields. -/
def DiscreteSeriesGroupedRangeStatement : Prop :=
  DiscreteSeriesGroupedRangeFor ℝ realParameterSystem ∧
  DiscreteSeriesGroupedRangeFor ℂ complexParameterSystem

theorem discreteSeriesGroupedRange : DiscreteSeriesGroupedRangeStatement :=
  ⟨groupedRange discreteSeriesGroupedLocal.1 discreteSeriesGroupedSorting.1
      discreteSeriesInternalNormalizedKernel.1 discreteSeriesSpectatorShuffle.1,
    groupedRange discreteSeriesGroupedLocal.2 discreteSeriesGroupedSorting.2
      discreteSeriesInternalNormalizedKernel.2 discreteSeriesSpectatorShuffle.2⟩

end Langlands.NormalizedIntertwining.Archimedean
