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

private theorem exists_adjacent_descent {m : ℕ} {σ : Equiv.Perm (Fin m)} (hσ : σ ≠ 1) :
    ∃ i j : Fin m, i.val + 1 = j.val ∧ σ j < σ i := by
  cases m with
  | zero => exact (hσ (Subsingleton.elim _ _)).elim
  | succ m => exact PositiveSpherical.exists_descent hσ

/-- Closed-cone holomorphy for tempered blocks follows by peeling off an
adjacent descent, provided holomorphy is preserved by length-additive composition. -/
theorem temperedHolomorphyOnClosedCone_of_adjacent
    (hadj : TemperedAdjacentHolomorphy S)
    (hmul : TemperedHolomorphyOfLengthAdditiveProduct S) :
    TemperedHolomorphyOnClosedCone S := by
  intro a N B π hπ σ s hs
  suffices h : ∀ k (B' : BlockShape N) (π' : Blocks F B'),
      (∀ i, (π' i).IsIrreducibleAdmissible ∧ IsTemperedBlock S (π' i)) →
      ∀ (σ' : Equiv.Perm (Fin B'.length)), permutationInversionCount B'.length σ' = k →
        ∀ s' : Fin B'.length → ℂ,
          (∀ ij ∈ permutationInversions B'.length σ', 0 ≤ (s' ij.1 - s' ij.2).re) →
          IsNormalizedHolomorphicAt S a σ' π' s' from h _ B π hπ σ rfl s hs
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    clear B π hπ σ s hs
    intro B π hπ σ hk s hs
    by_cases hσ : σ = 1
    · subst σ
      obtain ⟨ds, hds⟩ := exists_temperedBlockParameters S (fun i => (hπ i).2)
      exact normalizedHolomorphicAt_one S a π s hds.1
    obtain ⟨i, j, hij, hd⟩ := exists_adjacent_descent hσ
    let τ := Equiv.swap i j
    have hprod : (σ * τ) * τ = σ := by simp [τ, mul_assoc]
    have hcount : permutationInversionCount B.length (σ * τ) + 1 =
        permutationInversionCount B.length σ :=
      permutationInversionCount_mul_simpleReflection hij hd
    have hlen : permutationInversionCount B.length ((σ * τ) * τ) =
        permutationInversionCount B.length (σ * τ) + permutationInversionCount B.length τ := by
      rw [hprod, show permutationInversionCount B.length τ = 1 from
        permutationInversionCount_simpleReflection hij]
      exact hcount.symm
    have hlt : i < j := by omega
    have hpair : (i, j) ∈ permutationInversions B.length σ :=
      (mem_permutationInversions_iff _ _ _).mpr ⟨hlt, hd⟩
    have hfirst := hadj a N B π hπ i j hij s (hs _ hpair)
    have hdesc : permutationInversionCount B.length (σ * τ) < k := by omega
    have hs' (ab) (hab : ab ∈ permutationInversions B.length (σ * τ)) :
        0 ≤ (permutedParameter τ s ab.1 - permutedParameter τ s ab.2).re := by
      refine hs (τ.symm ab.1, τ.symm ab.2) ?_
      rw [← hprod, (permutationInversions_mul_of_length_additive (σ * τ) τ hlen).1]
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨ab, hab, rfl⟩)
    have hsecond := ih _ hdesc (permutedShape B τ) (permutedBlocks τ π)
      (fun l => hπ (τ⁻¹ l)) (σ * τ) rfl (permutedParameter τ s) hs'
    exact hprod ▸ hmul a N B π hπ τ (σ * τ) hlen s hfirst hsecond

end Langlands.NormalizedIntertwining.Archimedean
