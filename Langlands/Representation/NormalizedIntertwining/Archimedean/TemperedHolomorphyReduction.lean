import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizedComposition
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedAdjacentReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedEqualInversions
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedNormalizedExistence

/-! # Reduction of archimedean tempered holomorphy to analytic inputs -/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

/-- The cocycle, closed-half-plane holomorphy for adjacent swaps, and the existence of
regular nonzero unnormalized values on the strict inversion cone. -/
def TemperedHolomorphyInputs (S : ParameterSystem F) : Prop :=
  NormalizedCocycleFor F S ∧ TemperedAdjacentHolomorphy S ∧
    TemperedStrictUnnormalizedNonvanishing S

/-- Each permutation has a strict point where an unnormalized presentation can be
normalized. This gives existence of normalized meromorphic presentations. -/
theorem temperedNormalizedPresentationExistence_of_strict
    (hstrict : TemperedStrictUnnormalizedNonvanishing S)
    (hε : ∀ a xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    (hnum : ∀ {m : ℕ} (σ : Equiv.Perm (Fin m)) (ds : Fin m → List S.Param)
      (s : Fin m → ℂ), (∀ i x, x ∈ ds i → S.exponentRe x = 0) →
        (∀ ij ∈ permutationInversions m σ, 0 ≤ (s ij.1 - s ij.2).re) →
          normalizingNumerator S σ ds s ≠ 0) :
    TemperedNormalizedPresentationExistence S := by
  intro a N B π hπ σ
  let s : Fin B.length → ℂ := fun i => -(i.val : ℂ)
  have hs : ∀ ij ∈ permutationInversions B.length σ, 0 < (s ij.1 - s ij.2).re := by
    intro ij hij
    have hi : ij.1.val < ij.2.val := ((mem_permutationInversions_iff _ _ _).mp hij).1
    have hi' : (ij.1.val : ℝ) < (ij.2.val : ℝ) := by exact_mod_cast hi
    simp only [s, Complex.sub_re, Complex.neg_re, Complex.natCast_re]
    linarith only [hi']
  obtain ⟨U, hU, hUs, _⟩ := hstrict a N B π hπ σ s hs
  obtain ⟨ds, hds⟩ := exists_temperedBlockParameters S (fun i => (hπ i).2)
  obtain ⟨P, hP, _⟩ := normalizedHolomorphicAt_of_unnormalized hds.1 hU (hε a) hUs
    (hnum σ ds s hds.2 fun ij hij => (hs ij hij).le)
  exact ⟨P, hP⟩

/-- The normalized cocycle and existence of normalized meromorphic presentations give
holomorphic composition for tempered blocks. -/
theorem temperedHolomorphyOfLengthAdditiveProduct_of_cocycle
    (hcoc : NormalizedCocycleFor F S) (hex : TemperedNormalizedPresentationExistence S)
    (hε : ∀ a xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ))) :
    TemperedHolomorphyOfLengthAdditiveProduct S := by
  intro a N B π hπ σ τ _ s hP hQ
  exact normalizedHolomorphicAt_mul hcoc (hε a) (fun i => (hπ i).1) hP hQ
    (hex a N B π hπ (τ * σ))

private theorem temperedHolomorphyFor_of_inputs
    (h : TemperedHolomorphyInputs S)
    (hε : ∀ a xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    (hnum : ∀ {m : ℕ} (σ : Equiv.Perm (Fin m)) (ds : Fin m → List S.Param)
      (s : Fin m → ℂ), (∀ i x, x ∈ ds i → S.exponentRe x = 0) →
        (∀ ij ∈ permutationInversions m σ, 0 ≤ (s ij.1 - s ij.2).re) →
          normalizingNumerator S σ ds s ≠ 0)
    (htransfer : TemperedStrictUnnormalizedNonvanishing S → TemperedStrictNonvanishing S) :
    TemperedHolomorphyFor F S := by
  obtain ⟨hcoc, hadj, hstrict⟩ := h
  have hex := temperedNormalizedPresentationExistence_of_strict hstrict hε hnum
  have hprod := temperedHolomorphyOfLengthAdditiveProduct_of_cocycle hcoc hex hε
  have hhol := temperedHolomorphyOnClosedCone_of_adjacent hadj hprod
  exact temperedHolomorphyFor_of_strict_and_equal hcoc hhol (htransfer hstrict)
    (temperedInjectivityOnEqualInversions_of_cocycle hcoc hhol)

/-- The analytic inputs for real and complex blocks imply MW §I.1 (2). -/
theorem temperedHolomorphyStatement_of_inputs
    (hℝ : TemperedHolomorphyInputs realParameterSystem)
    (hℂ : TemperedHolomorphyInputs complexParameterSystem) : TemperedHolomorphyStatement := by
  exact ⟨temperedHolomorphyFor_of_inputs hℝ realPairEpsilon_differentiable
      (fun σ ds s hds => (realNormalizingFactors_ne_zero_of_tempered σ ds s hds).1)
      realTemperedStrictNonvanishing_of_unnormalized,
    temperedHolomorphyFor_of_inputs hℂ complexPairEpsilon_differentiable
      (fun σ ds s hds => (complexNormalizingFactors_ne_zero_of_tempered σ ds s hds).1)
      complexTemperedStrictNonvanishing_of_unnormalized⟩

end Langlands.NormalizedIntertwining.Archimedean
