import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointAdjacentExchangeRegularity
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointInversionHolomorphy

/-! # Reordering fine data inside the groups of a refinement -/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {N : ℕ} (B : BlockShape N) (R : BlockRefinement B)

theorem internalRefinementPermutation_mul (σ τ : ∀ i, Equiv.Perm (Fin (R i).length)) :
    internalRefinementPermutation B R (fun i => σ i * τ i) =
      internalRefinementPermutation B R σ * internalRefinementPermutation B R τ := by
  ext j
  obtain ⟨⟨i, l⟩, rfl⟩ := (B.flattenBlockEquiv R).surjective j
  rw [Equiv.Perm.mul_apply, internalRefinementPermutation_apply,
    internalRefinementPermutation_apply, internalRefinementPermutation_apply]
  rfl

variable {F : Type} [RCLike F]

/-- Fine permutation of the whole refinement gives the same data as separately
permuting the fine blocks and exponents within each coarse block. -/
theorem permutedRefinement_inducingData (σ : ∀ i, Equiv.Perm (Fin (R i).length))
    (δ : ∀ i, Blocks F (R i)) (s : Fin B.length → ℂ) (v : ∀ i, Fin (R i).length → ℂ) :
    let w := internalRefinementPermutation B R σ
    let T := blockDiagonalRefinement B R σ
    permutedShape (B.flatten R) w = B.flatten T ∧
      HEq (permutedBlocks w (flattenedBlocks δ))
        (flattenedBlocks (B := B) (S := T) (fun i => permutedBlocks (σ i) (δ i))) ∧
      permutedParameter w (complexRefinedParameter B R v s) =
        complexRefinedParameter B T (fun i => permutedParameter (σ i) (v i)) s := by
  intro w T
  let e := B.flattenBlockEquiv R
  have hindex (i : Fin B.length) (j : Fin (R i).length) :
      w⁻¹ (e ⟨i, j⟩) = e ⟨i, (σ i)⁻¹ j⟩ := by
    rw [show w = internalRefinementPermutation B R σ from rfl, internalRefinementPermutation_inv,
      internalRefinementPermutation_apply]
  refine ⟨?_, ?_, ?_⟩
  · change (B.flatten R).permute w⁻¹ = B.flatten T
    rw [show w = internalRefinementPermutation B R σ from rfl, internalRefinementPermutation_inv]
    exact permute_flatten_internalRefinementPermutation B R (fun i => (σ i)⁻¹)
  · apply Function.hfunext rfl
    intro j j' hj
    cases hj
    obtain ⟨⟨i, l⟩, rfl⟩ := e.surjective j
    change HEq ((fun p : Σ b, Fin (R b).length => δ p.1 p.2) (e.symm (w⁻¹ (e ⟨i, l⟩))))
      ((fun p : Σ b, Fin (R b).length => δ p.1 ((σ p.1)⁻¹ p.2)) (e.symm (e ⟨i, l⟩)))
    rw [hindex, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · funext j
    obtain ⟨⟨i, l⟩, rfl⟩ := e.surjective j
    change (fun p : Σ b, Fin (R b).length => s p.1 + v p.1 p.2) (e.symm (w⁻¹ (e ⟨i, l⟩))) =
      (fun p : Σ b, Fin (R b).length => s p.1 + v p.1 ((σ p.1)⁻¹ p.2)) (e.symm (e ⟨i, l⟩))
    rw [hindex, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

variable [MeasurableSpace F] {S : ParameterSystem F}

/-- On discrete-series data that are decreasing within each coarse group,
every permutation restricted to the groups has a regular normalized value. -/
def DiscreteSeriesGroupedHolomorphyFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (R : BlockRefinement B)
    (δ : ∀ i, Blocks F (R i)),
    (∀ i j, ((δ i) j).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S ((δ i) j) x) →
    ∀ (s : Fin B.length → ℂ) (v : ∀ i, Fin (R i).length → ℂ)
      (σ : ∀ i, Equiv.Perm (Fin (R i).length)),
      (∀ i, Antitone fun j => (v i j).re) →
      ∃ A, IsNormalizedValue S a (internalRefinementPermutation B R σ) (flattenedBlocks δ)
        (complexRefinedParameter B R v s) A

theorem discreteSeriesGroupedHolomorphy_of_inversions
    (hH : DiscreteSeriesInversionHolomorphyFor F S (Set.Ioi (-1))) :
    DiscreteSeriesGroupedHolomorphyFor F S := by
  intro a N B R δ hδ s v σ hOrder
  let e := B.flattenBlockEquiv R
  let θ := complexRefinedParameter B R v s
  let w := internalRefinementPermutation B R σ
  refine exists_normalizedValue_of_nonnegativeInversions hH a (flattenedBlocks δ)
    (fun j => hδ (e.symm j).1 (e.symm j).2) w θ ?_
  rintro ⟨p, q⟩ hpq
  obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective p
  obtain ⟨⟨i', j'⟩, rfl⟩ := e.surjective q
  obtain ⟨hii, hjj, _⟩ := (mem_blockDiagonal_inversions_iff B R σ i i' j j').mp hpq
  subst i'
  change 0 ≤ ((s (e.symm (e ⟨i, j⟩)).1 + v (e.symm (e ⟨i, j⟩)).1 (e.symm (e ⟨i, j⟩)).2) -
    (s (e.symm (e ⟨i, j'⟩)).1 + v (e.symm (e ⟨i, j'⟩)).1 (e.symm (e ⟨i, j'⟩)).2)).re
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Complex.sub_re, sub_nonneg,
    Complex.add_re, Complex.add_re]
  exact add_le_add_right (hOrder i (show j ≤ j' from hjj.le)) (s i).re

/-- Regularity for permutations confined to decreasing coarse groups over ℝ and ℂ. -/
def DiscreteSeriesGroupedHolomorphyStatement : Prop :=
  DiscreteSeriesGroupedHolomorphyFor ℝ realParameterSystem ∧
  DiscreteSeriesGroupedHolomorphyFor ℂ complexParameterSystem

theorem discreteSeriesGroupedHolomorphy : DiscreteSeriesGroupedHolomorphyStatement :=
  ⟨discreteSeriesGroupedHolomorphy_of_inversions realDiscreteInversionHolomorphy,
    discreteSeriesGroupedHolomorphy_of_inversions discreteSeriesInversionHalfPlane.1⟩

end Langlands.NormalizedIntertwining.Archimedean
