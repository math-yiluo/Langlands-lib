import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentUnitaryHolomorphy
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedHolomorphyReduction

/-!
# Adjacent holomorphy for tempered blocks from the strict and the unitary cases

Mœglin–Waldspurger (1989), §I.1 (2) and (3), pp. 607–608, for `F = ℝ` and `F = ℂ`. For an
adjacent transposition `(i j)` and tempered blocks, `N((i j), π, ·)` is holomorphic on the closed
half-plane `Re(s_i - s_j) ≥ 0`. On the open half-plane this follows from a regular unnormalized
presentation and the nonvanishing of the normalizing numerator; on the line `Re(s_i - s_j) = 0`
from MW §I.1 (3) for unitarizable blocks, once tempered blocks are unitarizable. See the paired
Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

variable {F : Type} [RCLike F] [MeasurableSpace F]

/-- Every irreducible admissible block of `GL_n(F)` that is tempered for the archimedean data
`S` is unitarizable for `S`. -/
def TemperedUnitarizableFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (n : ℕ) (b : Block F n), b.IsIrreducibleAdmissible → IsTemperedBlock S b →
    S.IsUnitarizable b

/-- Closed-half-plane holomorphy for adjacent swaps of tempered blocks, from regular nonzero
unnormalized values on the strict inversion cone, MW §I.1 (3) for adjacent swaps of
unitarizable blocks, unitarizability of tempered blocks, entire `ε`-factors, and nonvanishing of
the normalizing numerator on the closed inversion cone for tempered parameters. -/
theorem temperedAdjacentHolomorphy_of_strict_of_unitary {S : ParameterSystem F}
    (hstrict : TemperedStrictUnnormalizedNonvanishing S)
    (hunit : AdjacentUnitaryHolomorphyFor F S) (htemp : TemperedUnitarizableFor F S)
    (hε : ∀ a xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    (hnum : ∀ {m : ℕ} (σ : Equiv.Perm (Fin m)) (ds : Fin m → List S.Param)
      (s : Fin m → ℂ), (∀ i x, x ∈ ds i → S.exponentRe x = 0) →
        (∀ ij ∈ permutationInversions m σ, 0 ≤ (s ij.1 - s ij.2).re) →
          normalizingNumerator S σ ds s ≠ 0) :
    TemperedAdjacentHolomorphy S := by
  intro a N B π hπ i j hij s hs
  rcases hs.lt_or_eq with hlt | heq
  · have hinv : permutationInversions B.length (Equiv.swap i j) = {(i, j)} :=
      permutationInversions_adjacentSwap hij
    have hs' : ∀ ij ∈ permutationInversions B.length (Equiv.swap i j),
        0 < (s ij.1 - s ij.2).re := by
      rw [hinv]
      intro ij hij'
      rw [Finset.mem_singleton] at hij'
      subst hij'
      exact hlt
    obtain ⟨U, hU, hUs, -⟩ := hstrict a N B π hπ _ s hs'
    obtain ⟨ds, hds⟩ := exists_temperedBlockParameters S (fun k => (hπ k).2)
    exact normalizedHolomorphicAt_of_unnormalized hds.1 hU (hε a) hUs
      (hnum _ ds s hds.2 fun ij hij' => (hs' ij hij').le)
  · exact hunit a N B π (fun k => ⟨(hπ k).1, htemp _ _ (hπ k).1 (hπ k).2⟩) i j hij.symm s
      heq.symm

/-- MW §I.1 (2) for `GL_N(ℝ)` and `GL_N(ℂ)` from the normalized cocycle, MW §I.1 (3) for
adjacent swaps of unitarizable blocks, unitarizability of tempered blocks, and regular nonzero
unnormalized values on the strict inversion cone. -/
theorem temperedHolomorphyStatement_of_unitary_inputs
    (hcocℝ : NormalizedCocycleFor ℝ realParameterSystem)
    (hcocℂ : NormalizedCocycleFor ℂ complexParameterSystem)
    (hunit : AdjacentUnitaryHolomorphyStatement)
    (htempℝ : TemperedUnitarizableFor ℝ realParameterSystem)
    (htempℂ : TemperedUnitarizableFor ℂ complexParameterSystem)
    (hstrictℝ : TemperedStrictUnnormalizedNonvanishing realParameterSystem)
    (hstrictℂ : TemperedStrictUnnormalizedNonvanishing complexParameterSystem) :
    TemperedHolomorphyStatement :=
  temperedHolomorphyStatement_of_inputs
    ⟨hcocℝ, temperedAdjacentHolomorphy_of_strict_of_unitary hstrictℝ hunit.1 htempℝ
      realPairEpsilon_differentiable
      (fun σ ds s hds => (realNormalizingFactors_ne_zero_of_tempered σ ds s hds).1), hstrictℝ⟩
    ⟨hcocℂ, temperedAdjacentHolomorphy_of_strict_of_unitary hstrictℂ hunit.2 htempℂ
      complexPairEpsilon_differentiable
      (fun σ ds s hds => (complexNormalizingFactors_ne_zero_of_tempered σ ds s hds).1),
      hstrictℂ⟩

end Langlands.NormalizedIntertwining.Archimedean
