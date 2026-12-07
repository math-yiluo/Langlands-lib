import Langlands.Group.GL.PermutationInversionComposition
import Langlands.Group.GL.PositiveIntertwiningSpherical
import Langlands.Representation.NormalizedIntertwining.Archimedean.IdentityPresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizedComposition
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizedPresentationExistence
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryInversionHolomorphyReduction

/-!
# Proof of the reduction of archimedean unitary holomorphy to adjacent transpositions

Induction on the number of inversions: an adjacent descent `(i, i+1)` of `σ` factors
`σ = (σ (i i+1)) (i i+1)` with additive inversion counts, and the composition lemma
`normalizedHolomorphicAt_mul` combines the holomorphy of the two factors. See the paired
Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

/-- For archimedean data `S` whose `ε`-factors are entire, holomorphy of the normalized
operators of adjacent transpositions of unitarizable blocks on the unitary axis gives the
same for every permutation on the condition `Re(s_i - s_j) = 0` on `inv(σ)`, given the
cocycle relation, Langlands parameters of irreducible admissible blocks, and normalized
presentations of every permutation. -/
theorem unitaryInversionHolomorphy_of_adjacent
    (hcoc : NormalizedCocycleFor F S)
    (hε : ∀ a xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    (hpar : ∀ (N : ℕ) (B : BlockShape N) (π : Blocks F B),
      (∀ i, (π i).IsIrreducibleAdmissible) → ∃ ds, IsBlockParameters S π ds)
    (hR : ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
      (∀ i, (π i).IsIrreducibleAdmissible) → ∀ σ : Equiv.Perm (Fin B.length),
        ∃ R : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ),
          IsNormalizedPresentation S a σ π R)
    (hadj : AdjacentUnitaryHolomorphyFor F S) :
    UnitaryInversionHolomorphyFor F S := by
  intro a N B π hπ σ s hs
  suffices h : ∀ k (B' : BlockShape N) (π' : Blocks F B'),
      (∀ i, (π' i).IsIrreducibleAdmissible ∧ S.IsUnitarizable (π' i)) →
      ∀ (σ' : Equiv.Perm (Fin B'.length)), permutationInversionCount B'.length σ' = k →
        ∀ s' : Fin B'.length → ℂ,
          (∀ ij ∈ permutationInversions B'.length σ', (s' ij.1 - s' ij.2).re = 0) →
          IsNormalizedHolomorphicAt S a σ' π' s' from h _ B π hπ σ rfl s hs
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    clear B π hπ σ s hs
    intro B π hπ σ hk s hs
    have hirr : ∀ i, (π i).IsIrreducibleAdmissible := fun i => (hπ i).1
    by_cases hσ : σ = 1
    · subst σ
      obtain ⟨ds, hds⟩ := hpar N B π hirr
      exact normalizedHolomorphicAt_one S a π s hds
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
    have hfirst := hadj a N B π hπ i j hij s (hs _ hpair)
    have hdesc : permutationInversionCount B.length (σ * τ) < k := by omega
    have hs' (ab) (hab : ab ∈ permutationInversions B.length (σ * τ)) :
        (permutedParameter τ s ab.1 - permutedParameter τ s ab.2).re = 0 := by
      refine hs (τ.symm ab.1, τ.symm ab.2) ?_
      rw [← hprod, (permutationInversions_mul_of_length_additive (σ * τ) τ hlen).1]
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨ab, hab, rfl⟩)
    have hsecond := ih _ hdesc (permutedShape B τ) (permutedBlocks τ π)
      (fun l => hπ (τ⁻¹ l)) (σ * τ) rfl (permutedParameter τ s) hs'
    exact hprod ▸ normalizedHolomorphicAt_mul hcoc (hε a) hirr hfirst hsecond
      (hR a N B π hirr ((σ * τ) * τ))

/-- The archimedean cocycle relation, the existence of presentations of the unnormalized
operators, and holomorphy for adjacent transpositions imply the first assertion of
MW §I.1 (3) for `GL_N(ℝ)` and for `GL_N(ℂ)`. -/
theorem unitaryInversionHolomorphyReduction : UnitaryInversionHolomorphyReductionStatement := by
  intro hcoc hunn hadj
  exact ⟨unitaryInversionHolomorphy_of_adjacent hcoc.1 realPairEpsilon_differentiable
      (fun _ _ _ hπ => exists_realBlockParameters hπ)
      (fun a _ _ _ hπ σ => exists_realNormalizedPresentation hunn.1 a hπ σ) hadj.1,
    unitaryInversionHolomorphy_of_adjacent hcoc.2 complexPairEpsilon_differentiable
      (fun _ _ _ hπ => exists_complexBlockParameters hπ)
      (fun a _ _ _ hπ σ => exists_complexNormalizedPresentation hunn.2 a hπ σ) hadj.2⟩

end Langlands.NormalizedIntertwining.Archimedean
