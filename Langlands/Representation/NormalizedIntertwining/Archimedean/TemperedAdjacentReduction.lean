import Langlands.Group.GL.PermutationInversionComposition
import Langlands.Group.GL.PositiveIntertwiningSpherical
import Langlands.Representation.NormalizedIntertwining.Archimedean.IdentityPresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedNonvanishingReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedParameters

/-! # Closed-cone holomorphy from adjacent transpositions -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

/-- Holomorphy for an adjacent swap of tempered blocks on the closed half-plane
of its inversion difference. -/
def TemperedAdjacentHolomorphy (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ IsTemperedBlock S (π i)) →
    ∀ (i j : Fin B.length), i.val + 1 = j.val →
      ∀ s : Fin B.length → ℂ, 0 ≤ (s i - s j).re →
        IsNormalizedHolomorphicAt S a (Equiv.swap i j) π s

/-- Holomorphy of both factors at the respective parameters implies holomorphy
of the length-additive product for tempered blocks. -/
def TemperedHolomorphyOfLengthAdditiveProduct (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ IsTemperedBlock S (π i)) →
    ∀ (σ τ : Equiv.Perm (Fin B.length)),
      permutationInversionCount B.length (τ * σ) =
        permutationInversionCount B.length τ + permutationInversionCount B.length σ →
      ∀ s : Fin B.length → ℂ,
        IsNormalizedHolomorphicAt S a σ π s →
        IsNormalizedHolomorphicAt S a (B := permutedShape B σ) τ
          (permutedBlocks σ π) (permutedParameter σ s) →
        IsNormalizedHolomorphicAt S a (τ * σ) π s

/-- Closed-cone holomorphy for the reorderings of a tempered family follows from adjacent
holomorphy and length-additive composition on those reorderings. -/
theorem normalizedHolomorphicOnReorderings_of_adjacent
    {N : ℕ} {B : BlockShape N} {a : Fˣ} {π : Blocks F B}
    (hπ : ∀ i, IsTemperedBlock S (π i))
    (hadj : ∀ (ρ : Equiv.Perm (Fin B.length)) (i j : Fin B.length), i.val + 1 = j.val →
      ∀ s : Fin B.length → ℂ, 0 ≤ (s i - s j).re →
        IsNormalizedHolomorphicAt S a (B := permutedShape B ρ) (Equiv.swap i j)
          (permutedBlocks ρ π) s)
    (hmul : ∀ (ρ σ τ : Equiv.Perm (Fin B.length)),
      permutationInversionCount B.length (τ * σ) =
        permutationInversionCount B.length τ + permutationInversionCount B.length σ →
      ∀ s : Fin B.length → ℂ,
        IsNormalizedHolomorphicAt S a (B := permutedShape B ρ) σ (permutedBlocks ρ π) s →
        IsNormalizedHolomorphicAt S a (B := permutedShape B (σ * ρ)) τ
          (permutedBlocks (σ * ρ) π) (permutedParameter (B := B) σ s) →
        IsNormalizedHolomorphicAt S a (B := permutedShape B ρ) (τ * σ)
          (permutedBlocks ρ π) s) :
    NormalizedHolomorphicOnReorderings S a π := by
  intro ρ σ s hs
  suffices h : ∀ k (ρ σ : Equiv.Perm (Fin B.length)),
      permutationInversionCount B.length σ = k →
        ∀ s : Fin B.length → ℂ,
          (∀ ij ∈ permutationInversions B.length σ, 0 ≤ (s ij.1 - s ij.2).re) →
          IsNormalizedHolomorphicAt S a (B := permutedShape B ρ) σ
            (permutedBlocks ρ π) s from h _ ρ σ rfl s hs
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    clear ρ σ s hs
    intro ρ σ hk s hs
    by_cases hσ : σ = 1
    · subst σ
      obtain ⟨ds, hds⟩ := exists_temperedBlockParameters S
        (π := permutedBlocks ρ π) (fun i => hπ (ρ⁻¹ i))
      exact normalizedHolomorphicAt_one S a (permutedBlocks ρ π) s hds.1
    obtain ⟨i, j, hij, hd⟩ := Langlands.GeneralLinear.PositiveSpherical.exists_adjacent_descent hσ
    let τ := Equiv.swap i j
    have hprod : (σ * τ) * τ = σ := by simp [τ, mul_assoc]
    have hcount : permutationInversionCount B.length (σ * τ) + 1 =
        permutationInversionCount B.length σ :=
      permutationInversionCount_mul_simpleReflection hij.symm hd
    have hlen : permutationInversionCount B.length ((σ * τ) * τ) =
        permutationInversionCount B.length (σ * τ) + permutationInversionCount B.length τ := by
      rw [hprod, show permutationInversionCount B.length τ = 1 from
        permutationInversionCount_simpleReflection hij.symm]
      exact hcount.symm
    have hlt : i < j := by omega
    have hpair : (i, j) ∈ permutationInversions B.length σ :=
      (mem_permutationInversions_iff _ _ _).mpr ⟨hlt, hd⟩
    have hfirst := hadj ρ i j hij.symm s (hs _ hpair)
    have hdesc : permutationInversionCount B.length (σ * τ) < k := by omega
    have hs' (ab) (hab : ab ∈ permutationInversions B.length (σ * τ)) :
        0 ≤ (permutedParameter (B := B) τ s ab.1 - permutedParameter (B := B) τ s ab.2).re := by
      refine hs (τ.symm ab.1, τ.symm ab.2) ?_
      rw [← hprod, (permutationInversions_mul_of_length_additive (σ * τ) τ hlen).1]
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨ab, hab, rfl⟩)
    have hsecond := ih _ hdesc (τ * ρ) (σ * τ) rfl (permutedParameter (B := B) τ s) hs'
    exact hprod ▸ hmul ρ τ (σ * τ) hlen s hfirst hsecond

/-- Closed-cone holomorphy for tempered blocks follows by peeling off an
adjacent descent, provided holomorphy is preserved by length-additive composition. -/
theorem temperedHolomorphyOnClosedCone_of_adjacent
    (hadj : TemperedAdjacentHolomorphy S)
    (hmul : TemperedHolomorphyOfLengthAdditiveProduct S) :
    TemperedHolomorphyOnClosedCone S := by
  intro a N B π hπ σ s hs
  exact normalizedHolomorphicOnReorderings_of_adjacent (a := a) (π := π) (fun i => (hπ i).2)
    (fun ρ => hadj a N (permutedShape B ρ) (permutedBlocks ρ π) (fun i => hπ (ρ⁻¹ i)))
    (fun ρ => hmul a N (permutedShape B ρ) (permutedBlocks ρ π) (fun i => hπ (ρ⁻¹ i)))
    1 σ s hs

end Langlands.NormalizedIntertwining.Archimedean
