import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointInternalNormalizedRange
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointReversalShuffleImage

/-!
# Local range comparisons with spectators
-/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric LeviTensor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

/-- In a regular reversal-shuffle square, the normalized product has the
comparison range if the preceding arrow is onto or the comparison range has
an irreducible induced realization. -/
theorem normalizedValue_range_eq_of_reversalShuffle
    (hcoc : DiscreteSeriesNormalizedCocycleFor F S)
    (hshuffle : DiscreteSeriesReversalShuffleImageFor F S)
    {a : Fˣ} {N : ℕ} {B : BlockShape N} {π : Blocks F B}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x)
    {R σ τ W : Equiv.Perm (Fin B.length)} {s : Fin B.length → ℂ}
    (hperm : W * τ = σ * R)
    {A : InducedMap π s (permutedBlocks R π) (permutedParameter R s)}
    {D : InducedMap (permutedBlocks R π) (permutedParameter R s)
      (permutedBlocks (B := permutedShape B R) σ (permutedBlocks R π))
      (permutedParameter (B := permutedShape B R) σ (permutedParameter R s))}
    {P : InducedMap π s (permutedBlocks τ π) (permutedParameter τ s)}
    {Q : InducedMap (permutedBlocks τ π) (permutedParameter τ s)
      (permutedBlocks (B := permutedShape B τ) W (permutedBlocks τ π))
      (permutedParameter (B := permutedShape B τ) W (permutedParameter τ s))}
    {U : InducedMap π s (permutedBlocks (σ * R) π) (permutedParameter (σ * R) s)}
    (hA : IsNormalizedValue S a R π s A)
    (hD : IsNormalizedValue S a (B := permutedShape B R) σ (permutedBlocks R π)
      (permutedParameter R s) D)
    (hP : IsNormalizedValue S a τ π s P)
    (hQ : IsNormalizedValue S a (B := permutedShape B τ) W (permutedBlocks τ π)
      (permutedParameter τ s) Q)
    (hU : IsNormalizedValue S a (σ * R) π s U)
    (hRange : Function.Surjective P.val ∨
      ∃ (C : BlockShape N) (J : Blocks F C) (t : Fin C.length → ℂ)
        (E : InducedMap J t (permutedBlocks (σ * R) π) (permutedParameter (σ * R) s)),
        Function.Injective E.val ∧ inducedFunctionRange E = inducedFunctionRange Q ∧
        IsIrreducibleGKModule (inducedRep J t) (inducedLie J t)) :
    inducedFunctionRange U = inducedFunctionRange Q := by
  have hreg : IsNormalizedHolomorphicAt S a (σ * R) π s := by
    obtain ⟨V, hV, hs, _⟩ := hU
    exact ⟨V, hV, hs⟩
  have hcomp := normalizedValue_compAt (hcoc a N B π hπ R σ) s hA hD hU
  have he : inducedFunctionRange U =
      inducedFunctionRange (HarishChandraPair.coefficientIntertwinersComp A D) := by
    ext g
    change (∃ f, (U.val f).val = g) ↔ (∃ f, (D.val (A.val f)).val = g)
    rw [hcomp]
    rfl
  obtain ⟨_, hOnto, hIrred⟩ :=
    hshuffle a N B π hπ R σ τ W s hperm A D P Q hA hD hP hQ hreg
  rw [he]
  rcases hRange with hPonto | ⟨C, J, t, E, hE, hEQ, hJ⟩
  · exact hOnto hPonto
  · exact hIrred C J t E hE hEQ hJ

/-- Two internal normalized permutations with the same coarse parameter
and target carrier have equal ranges if all their inner ranges agree. -/
def DiscreteSeriesSpectatorShuffleFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (R T : BlockRefinement B)
    (σ : ∀ i, Equiv.Perm (Fin (R i).length)) (τ : ∀ i, Equiv.Perm (Fin (T i).length))
    (δ : ∀ i, Blocks F (R i)) (ε : ∀ i, Blocks F (T i)),
    (∀ i j, ((δ i) j).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S ((δ i) j) x) →
    (∀ i j, ((ε i) j).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S ((ε i) j) x) →
    ∀ (s : Fin B.length → ℂ) (v : ∀ i, Fin (R i).length → ℂ)
      (u : ∀ i, Fin (T i).length → ℂ),
    let w := internalRefinementPermutation B R σ
    let z := internalRefinementPermutation B T τ
    let θ := complexRefinedParameter B R v s
    let η := complexRefinedParameter B T u s
    ∀ (A : InducedMap (flattenedBlocks δ) θ (permutedBlocks w (flattenedBlocks δ))
        (permutedParameter w θ))
      (D : InducedMap (flattenedBlocks ε) η (permutedBlocks z (flattenedBlocks ε))
        (permutedParameter z η))
      (Q : ∀ i, InternalRefinementMap σ δ v i)
      (P : ∀ i, InternalRefinementMap τ ε u i),
      IsNormalizedValue S a w (flattenedBlocks δ) θ A →
      IsNormalizedValue S a z (flattenedBlocks ε) η D →
      (∀ i, IsNormalizedValue S a (σ i) (δ i) (v i) (Q i)) →
      (∀ i, IsNormalizedValue S a (τ i) (ε i) (u i) (P i)) →
      inducedKFinite (flattenedBlocks (fun i => permutedBlocks (σ i) (δ i)))
        (complexRefinedParameter B (fun i => permutedShape (R i) (σ i))
          (fun i => permutedParameter (σ i) (v i)) s) =
      inducedKFinite (flattenedBlocks (fun i => permutedBlocks (τ i) (ε i)))
        (complexRefinedParameter B (fun i => permutedShape (T i) (τ i))
          (fun i => permutedParameter (τ i) (u i)) s) →
      (∀ i, inducedFunctionRange (Q i) = inducedFunctionRange (P i)) →
      inducedFunctionRange A = inducedFunctionRange D

private theorem discreteSeriesSpectatorShuffleFor_of_range
    (h : DiscreteSeriesInternalNormalizedRangeFor F S) : DiscreteSeriesSpectatorShuffleFor F S := by
  intro a N B R T σ τ δ ε hδ hε s v u w z θ η A D Q P hA hD hQ hP hTarget hInner
  have hLocal : refinedInnerFunctionRange Q = refinedInnerFunctionRange P := by
    funext i
    exact SetLike.coe_injective (hInner i)
  ext g
  change (∃ f, (A.val f).val = g) ↔ (∃ f, (D.val f).val = g)
  rw [h a N B R σ δ hδ s v A Q hA hQ g, h a N B T τ ε hε s u D P hD hP g, hTarget, hLocal]

/-- The local range comparison with spectators over both archimedean fields. -/
def DiscreteSeriesSpectatorShuffleStatement : Prop :=
  DiscreteSeriesSpectatorShuffleFor ℝ realParameterSystem ∧
    DiscreteSeriesSpectatorShuffleFor ℂ complexParameterSystem

theorem discreteSeriesSpectatorShuffle : DiscreteSeriesSpectatorShuffleStatement :=
  ⟨discreteSeriesSpectatorShuffleFor_of_range discreteSeriesInternalNormalizedRange.1,
    discreteSeriesSpectatorShuffleFor_of_range discreteSeriesInternalNormalizedRange.2⟩

end Langlands.NormalizedIntertwining.Archimedean
