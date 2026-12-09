import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSpectatorShuffle
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexAdjacentInverse
import Langlands.Representation.NormalizedIntertwining.Archimedean.IdentityPresentation

/-! # A reversal-shuffle comparison with one active interval -/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric LeviTensor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

private theorem identity_ranges {a : Fˣ} {N : ℕ} {B : BlockShape N} {π : Blocks F B}
    {s : Fin B.length → ℂ} {τ W w : Equiv.Perm (Fin B.length)}
    (hτ : τ = 1) (hW : W = 1) (hmul : W * τ = w)
    {U : InducedMap π s (permutedBlocks w π) (permutedParameter w s)}
    {Q : InducedMap (permutedBlocks τ π) (permutedParameter τ s)
      (permutedBlocks (B := permutedShape B τ) W (permutedBlocks τ π))
      (permutedParameter (B := permutedShape B τ) W (permutedParameter τ s))}
    (hU : IsNormalizedValue S a w π s U)
    (hQ : IsNormalizedValue S a (B := permutedShape B τ) W (permutedBlocks τ π)
      (permutedParameter τ s) Q) :
    inducedFunctionRange U = inducedFunctionRange Q := by
  subst τ
  subst W
  subst w
  change IsNormalizedValue S a 1 π s U at hU
  rw [normalizedValue_one S a hU, normalizedValue_one S a hQ]
  rfl

set_option maxHeartbeats 1500000 in
/-- In a refinement where only one block moves, a regular reversal-shuffle
comparison on that block gives equality of the two outer normalized ranges. -/
def DiscreteSeriesPointIntervalShuffleFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (R : BlockRefinement B) (i₀ : Fin B.length)
    (ρ σ τ W : ∀ i, Equiv.Perm (Fin (R i).length))
    (δ : ∀ i, Blocks F (R i)),
    (∀ i j, ((δ i) j).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S ((δ i) j) x) →
    (∀ i, W i * τ i = σ i * ρ i) →
    (∀ i, i ≠ i₀ → τ i = 1 ∧ W i = 1) →
    ∀ (s : Fin B.length → ℂ) (v : ∀ i, Fin (R i).length → ℂ),
    let T := fun i => permutedShape (R i) (τ i)
    let ε := fun i => permutedBlocks (τ i) (δ i)
    let u := fun i => permutedParameter (τ i) (v i)
    let α := fun i => σ i * ρ i
    let w := internalRefinementPermutation B R α
    let z := internalRefinementPermutation B T W
    let θ := complexRefinedParameter B R v s
    let η := complexRefinedParameter B T u s
    ∀ (U : InducedMap (flattenedBlocks δ) θ (permutedBlocks w (flattenedBlocks δ))
        (permutedParameter w θ))
      (V : InducedMap (flattenedBlocks ε) η (permutedBlocks z (flattenedBlocks ε))
        (permutedParameter z η))
      (P : ∀ i, InternalRefinementMap α δ v i)
      (Q : ∀ i, InternalRefinementMap (R := T) W ε u i),
      IsNormalizedValue S a w (flattenedBlocks δ) θ U →
      IsNormalizedValue S a z (flattenedBlocks ε) η V →
      (∀ i, IsNormalizedValue S a (α i) (δ i) (v i) (P i)) →
      (∀ i, IsNormalizedValue S a (B := T i) (W i) (ε i) (u i) (Q i)) →
      ∀ (A : InternalRefinementMap ρ δ v i₀)
        (D : InternalRefinementMap (R := fun i => permutedShape (R i) (ρ i))
          σ (fun i => permutedBlocks (ρ i) (δ i))
          (fun i => permutedParameter (ρ i) (v i)) i₀)
        (E : InternalRefinementMap τ δ v i₀),
        IsNormalizedValue S a (ρ i₀) (δ i₀) (v i₀) A →
        IsNormalizedValue S a (B := permutedShape (R i₀) (ρ i₀)) (σ i₀) (permutedBlocks (ρ i₀) (δ i₀))
          (permutedParameter (ρ i₀) (v i₀)) D →
        IsNormalizedValue S a (τ i₀) (δ i₀) (v i₀) E →
        (Function.Surjective E.val ∨
          ∃ (C : BlockShape (B.size i₀)) (J : Blocks F C) (t : Fin C.length → ℂ)
            (L : InducedMap J t (permutedBlocks (α i₀) (δ i₀)) (permutedParameter (α i₀) (v i₀))),
            Function.Injective L.val ∧ inducedFunctionRange L = inducedFunctionRange (Q i₀) ∧
              IsIrreducibleGKModule (inducedRep J t) (inducedLie J t)) →
        inducedFunctionRange U = inducedFunctionRange V

set_option maxHeartbeats 1500000 in
private theorem intervalShuffle_of_spectatorShuffle
    (hcoc : DiscreteSeriesNormalizedCocycleFor F S)
    (hshuffle : DiscreteSeriesReversalShuffleImageFor F S)
    (hs : DiscreteSeriesSpectatorShuffleFor F S) : DiscreteSeriesPointIntervalShuffleFor F S := by
  intro a N B R i₀ ρ σ τ W δ hδ hmul houtside s v T ε u α w z θ η U V P Q hU hV hP hQ
    A D E hA hD hE hRange
  have hε : ∀ i j, ((ε i) j).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S ((ε i) j) x :=
    fun i j => hδ i ((τ i)⁻¹ j)
  apply hs a N B R T α W δ ε hδ hε s v u U V P Q hU hV hP hQ
  · let target (β : ∀ i, Equiv.Perm (Fin (R i).length)) :=
      inducedKFinite (flattenedBlocks (fun i => permutedBlocks (β i) (δ i)))
        (complexRefinedParameter B (fun i => permutedShape (R i) (β i))
          (fun i => permutedParameter (β i) (v i)) s)
    change target α = target (fun i => W i * τ i)
    exact congrArg target (funext fun i => (hmul i).symm)
  · intro i
    by_cases hi : i = i₀
    · subst i
      exact normalizedValue_range_eq_of_reversalShuffle hcoc hshuffle (hδ i₀) (hmul i₀)
        hA hD hE (hQ i₀) (hP i₀) hRange
    · exact identity_ranges (houtside i hi).1 (houtside i hi).2 (hmul i) (hP i) (hQ i)

/-- The interval comparison over the real and complex fields. -/
def DiscreteSeriesPointIntervalShuffleStatement : Prop :=
  DiscreteSeriesPointIntervalShuffleFor ℝ realParameterSystem ∧
    DiscreteSeriesPointIntervalShuffleFor ℂ complexParameterSystem

theorem discreteSeriesPointIntervalShuffle : DiscreteSeriesPointIntervalShuffleStatement :=
  ⟨intervalShuffle_of_spectatorShuffle realDiscreteSeriesNormalizedCocycle
      discreteSeriesReversalShuffleImage.1 discreteSeriesSpectatorShuffle.1,
    intervalShuffle_of_spectatorShuffle ComplexAdjacent.discreteSeriesNormalizedCocycle_complex
      discreteSeriesReversalShuffleImage.2 discreteSeriesSpectatorShuffle.2⟩

end Langlands.NormalizedIntertwining.Archimedean
