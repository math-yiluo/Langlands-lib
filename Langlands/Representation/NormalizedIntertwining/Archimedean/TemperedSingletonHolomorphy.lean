import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizedComposition
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedAdjacentReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedEqualInversions
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedSingletonStrict

/-!
# Tempered holomorphy and nonvanishing for singleton blocks

On singleton block shapes, all reorderings are again singleton shapes. The adjacent-swap
holomorphy and the nonzero unnormalized values on the strict inversion cone suffice,
together with the normalized cocycle, for the closed-cone result.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean BlockShape

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

/-- Holomorphy and nonvanishing on the closed inversion cone for irreducible admissible
tempered blocks of size one. -/
def TemperedSingletonHolomorphyFor (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (π : Blocks F (singletons N)),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ IsTemperedBlock S (π i)) →
    ∀ (σ : Equiv.Perm (Fin N)) (s : Fin N → ℂ),
      (∀ ij ∈ permutationInversions N σ, 0 ≤ (s ij.1 - s ij.2).re) →
        IsNormalizedHolomorphicAt S a σ π s ∧
          ∀ A, IsNormalizedValue S a σ π s A → A ≠ 0

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
private theorem temperedSingletonHolomorphyFor_of_inputs
    (hcoc : NormalizedCocycleFor F S)
    (hadj : ∀ (a : Fˣ) (N : ℕ) (π : Blocks F (singletons N)),
      (∀ i, (π i).IsIrreducibleAdmissible ∧ IsTemperedBlock S (π i)) →
      ∀ (i j : Fin N), j.val = i.val + 1 →
        ∀ s : Fin N → ℂ, 0 ≤ (s i - s j).re →
          IsNormalizedHolomorphicAt S a (adjacentPerm i j) π s)
    (hstrict : TemperedSingletonStrictUnnormalizedNonvanishing F S)
    (hε : ∀ a xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    (hnum : ∀ {N : ℕ} (σ : Equiv.Perm (Fin N)) (ds : Fin N → List S.Param)
      (u : Fin N → ℂ), (∀ i x, x ∈ ds i → S.exponentRe x = 0) →
        (∀ ij ∈ permutationInversions N σ, 0 ≤ (u ij.1 - u ij.2).re) →
          normalizingNumerator S σ ds u ≠ 0)
    (hden : ∀ {N : ℕ} (π : Blocks F (singletons N)),
      (∀ i, (π i).IsIrreducibleAdmissible ∧ IsTemperedBlock S (π i)) →
      ∀ (σ : Equiv.Perm (Fin N)) (u : Fin N → ℂ) (ds : Fin N → List S.Param),
        IsBlockParameters S π ds →
          (∀ ij ∈ permutationInversions N σ, 0 < (u ij.1 - u ij.2).re) →
            ∀ a, normalizingDenominator S σ ds a u ≠ 0) :
    TemperedSingletonHolomorphyFor S := by
  intro a N π hπ σ s hs
  let πρ (ρ : Equiv.Perm (Fin N)) : Blocks F (singletons N) :=
    permutedBlocks (B := singletons N) ρ π
  have hperm (ρ : Equiv.Perm (Fin N)) :
      ∀ i, (πρ ρ i).IsIrreducibleAdmissible ∧ IsTemperedBlock S (πρ ρ i) :=
    fun i => hπ (ρ⁻¹ i)
  have hex (ρ ω : Equiv.Perm (Fin N)) :
      ∃ P, IsNormalizedPresentation S a (B := singletons N) ω (πρ ρ) P := by
    obtain ⟨u, hu⟩ := (inversionChamber_open_nonempty (B := singletons N) (σ := ω) 0).2
    obtain ⟨U, hU, hUs⟩ := hstrict a N (πρ ρ) (hperm ρ) ω
    obtain ⟨ds, hds⟩ := exists_temperedBlockParameters S
      (π := πρ ρ) (fun i => (hperm ρ i).2)
    obtain ⟨P, hP, _⟩ := normalizedHolomorphicAt_of_unnormalized
      (B := singletons N) (π := πρ ρ) (a := a) (σ := ω) (P₀ := U) (s := u) hds.1 hU (hε a)
      (hUs u hu).1 (hnum ω ds u hds.2 fun ij hij => (hu ij hij).le)
    exact ⟨P, hP⟩
  have hhol : NormalizedHolomorphicOnReorderings S a π :=
    normalizedHolomorphicOnReorderings_of_adjacent (a := a) (π := π) (fun i => (hπ i).2)
      (fun ρ i j hij => hadj a N (πρ ρ) (hperm ρ) i j hij.symm)
      (fun ρ τ ω _ u hP hQ =>
        normalizedHolomorphicAt_mul (B := singletons N) (π := πρ ρ) (a := a)
          (σ := τ) (τ := ω) (s := u) hcoc (hε a) (fun i => (hperm ρ i).1) hP hQ (hex ρ (ω * τ)))
  have hstrictValue (ρ ω : Equiv.Perm (Fin N)) (u : Fin N → ℂ)
      (hu : ∀ ij ∈ permutationInversions N ω, 0 < (u ij.1 - u ij.2).re) :
      ∀ A, IsNormalizedValue S a (B := singletons N) ω (πρ ρ) u A → A ≠ 0 := by
    intro A hA
    obtain ⟨U, hU, hUs⟩ := hstrict a N (πρ ρ) (hperm ρ) ω
    exact normalizedValue_ne_zero_of_unnormalized
      (B := singletons N) (π := πρ ρ) (a := a) (σ := ω) (s := u) (U := U) (hε a)
      (fun ds hds => hden (πρ ρ) (hperm ρ) ω u ds hds hu a)
      hU (hUs u hu).1 (hUs u hu).2 A hA
  refine ⟨hhol 1 σ s hs,
    normalizedValue_ne_zero_of_longest (B := singletons N) (π := π) (a := a)
      hcoc (fun i => (hπ i).1) hhol ?_ σ s⟩
  intro ρ
  exact normalizedValue_revPerm_ne_zero_of_strict_and_equal
    (B := singletons N) (π := πρ ρ) (a := a) hcoc (fun i => (hperm ρ i).1)
    (fun η => hhol (η * ρ)) (hstrictValue ρ) (fun η =>
      normalizedValue_injective_of_equalInversions (B := singletons N) (π := πρ (η * ρ))
        (a := a) hcoc (hperm (η * ρ)) (fun ξ => hhol (ξ * (η * ρ))))

/-- The real normalized cocycle implies tempered holomorphy and nonvanishing for real
singleton blocks. -/
theorem realTemperedSingletonHolomorphyFor_of_cocycle
    (hcoc : NormalizedCocycleFor ℝ realParameterSystem) :
    TemperedSingletonHolomorphyFor realParameterSystem := by
  refine temperedSingletonHolomorphyFor_of_inputs hcoc realSingletonAdjacentHolomorphy
    realTemperedSingletonStrictUnnormalizedNonvanishing realPairEpsilon_differentiable
    (fun σ ds s hds => (realNormalizingFactors_ne_zero_of_tempered σ ds s hds).1) ?_
  intro N π hπ σ u ds hds hu a
  have htemp := realBlockParameters_tempered (fun i => (hπ i).1) (fun i => (hπ i).2) hds
  exact (realNormalizingFactors_ne_zero_of_tempered σ ds u htemp.2).2 hu a

/-- The complex normalized cocycle implies tempered holomorphy and nonvanishing for complex
singleton blocks. -/
theorem complexTemperedSingletonHolomorphyFor_of_cocycle
    (hcoc : NormalizedCocycleFor ℂ complexParameterSystem) :
    TemperedSingletonHolomorphyFor complexParameterSystem := by
  refine temperedSingletonHolomorphyFor_of_inputs hcoc complexSingletonAdjacentHolomorphy
    complexTemperedSingletonStrictUnnormalizedNonvanishing complexPairEpsilon_differentiable
    (fun σ ds s hds => (complexNormalizingFactors_ne_zero_of_tempered σ ds s hds).1) ?_
  intro N π hπ σ u ds hds hu a
  have htemp := complexBlockParameters_tempered (fun i => (hπ i).1) (fun i => (hπ i).2) hds
  exact (complexNormalizingFactors_ne_zero_of_tempered σ ds u htemp.2).2 hu a

end Langlands.NormalizedIntertwining.Archimedean
