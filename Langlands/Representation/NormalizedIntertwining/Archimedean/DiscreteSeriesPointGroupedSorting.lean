import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointGroupedHolomorphy
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointInternalIntegral

/-! # The common decreasing fine order within coarse groups -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {N : ℕ} (B : BlockShape N) (R : BlockRefinement B)

/-- The order map from decreasing fine positions to the original positions of each group. -/
def groupedDecreasingOrder (v : ∀ i, Fin (R i).length → ℂ) (i : Fin B.length) :
    Equiv.Perm (Fin (R i).length) :=
  Tuple.sort (fun j => -(v i j).re)

theorem groupedDecreasingOrder_antitone (v : ∀ i, Fin (R i).length → ℂ) (i : Fin B.length) :
    Antitone (fun j => (v i (groupedDecreasingOrder B R v i j)).re) := by
  intro j j' hj
  exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun l => -(v i l).re) hj)

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

private theorem exists_normalizedValue_of_antitone
    (hH : DiscreteSeriesInversionHolomorphyFor F S (Set.Ioi (-1)))
    {M : ℕ} {C : BlockShape M} (a : Fˣ) (π : Blocks F C)
    (hπ : ∀ j, (π j).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π j) x)
    (w : Equiv.Perm (Fin C.length)) (s : Fin C.length → ℂ)
    (hs : Antitone fun j => (s j).re) :
    ∃ A, IsNormalizedValue S a w π s A := by
  refine exists_normalizedValue_of_nonnegativeInversions hH a π hπ w s ?_
  intro p hp
  rw [Complex.sub_re, sub_nonneg]
  exact hs ((mem_permutationInversions_iff _ _ _).mp hp).1.le

/-- The fine source sorted inside each group has regular normalized values both
on the whole refinement and in each group. A decreasing full source reaches
this grouped source by a regular normalized precomposition. -/
def DiscreteSeriesGroupedSortingFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (R : BlockRefinement B)
    (δ : ∀ i, Blocks F (R i)),
    (∀ i j, ((δ i) j).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S ((δ i) j) x) →
    ∀ (s : Fin B.length → ℂ) (v : ∀ i, Fin (R i).length → ℂ),
    let q := groupedDecreasingOrder B R v
    let T := blockDiagonalRefinement B R (fun i => (q i)⁻¹)
    let ε : ∀ i, Blocks F (T i) := fun i => permutedBlocks (q i)⁻¹ (δ i)
    let z := fun i => permutedParameter (q i)⁻¹ (v i)
    let θ := complexRefinedParameter B R v s
    let b := internalRefinementPermutation B R (fun i => (q i)⁻¹)
    (∀ i j, ((ε i) j).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S ((ε i) j) x) ∧
    (∀ σ : ∀ i, Equiv.Perm (Fin (T i).length),
      (∃ A, IsNormalizedValue S a (internalRefinementPermutation B T σ)
        (flattenedBlocks ε) (complexRefinedParameter B T z s) A) ∧
      (∃ Q : ∀ i, InternalRefinementMap σ ε z i,
        ∀ i, IsNormalizedValue S a (σ i) (ε i) (z i) (Q i))) ∧
    (∀ u : Equiv.Perm (Fin (B.flatten R).length),
      Antitone (fun j => (θ (u j)).re) →
      ∃ P, IsNormalizedValue S a (B := permutedShape (B.flatten R) u⁻¹)
        (b * u) (permutedBlocks u⁻¹ (flattenedBlocks δ)) (permutedParameter u⁻¹ θ) P)

set_option maxHeartbeats 2400000 in
private theorem groupedSorting
    (hH : DiscreteSeriesInversionHolomorphyFor F S (Set.Ioi (-1)))
    (hG : DiscreteSeriesGroupedHolomorphyFor F S) : DiscreteSeriesGroupedSortingFor F S := by
  intro a N B R δ hδ s v q T ε z θ b
  have hε i j : ((ε i) j).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S ((ε i) j) x :=
    hδ i (q i j)
  have hz i : Antitone fun j => (z i j).re := groupedDecreasingOrder_antitone B R v i
  refine ⟨hε, ?_, ?_⟩
  · intro σ
    refine ⟨hG a N B T ε hε s z σ hz, ?_⟩
    exact Classical.axiomOfChoice fun i =>
      exists_normalizedValue_of_antitone hH a (ε i) (hε i) (σ i) (z i) (hz i)
  · intro u hu
    let e := B.flattenBlockEquiv R
    exact exists_normalizedValue_of_antitone hH (C := permutedShape (B.flatten R) u⁻¹) a
      (permutedBlocks u⁻¹ (flattenedBlocks δ))
      (fun j => hδ (e.symm (u j)).1 (e.symm (u j)).2) (b * u) (permutedParameter u⁻¹ θ) hu

/-- Regularity for the common decreasing grouped source over both fields. -/
def DiscreteSeriesGroupedSortingStatement : Prop :=
  DiscreteSeriesGroupedSortingFor ℝ realParameterSystem ∧
  DiscreteSeriesGroupedSortingFor ℂ complexParameterSystem

theorem discreteSeriesGroupedSorting : DiscreteSeriesGroupedSortingStatement :=
  ⟨groupedSorting realDiscreteInversionHolomorphy discreteSeriesGroupedHolomorphy.1,
    groupedSorting discreteSeriesInversionHalfPlane.1 discreteSeriesGroupedHolomorphy.2⟩

end Langlands.NormalizedIntertwining.Archimedean
