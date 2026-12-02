import Langlands.Representation.Archimedean.SmoothInvariantQuotient
import Langlands.Representation.Archimedean.SmoothBanachRestriction

/-! # Banach realizations of closed invariant smooth subspaces -/

noncomputable section

open Set Topology
open scoped ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean.DerivativeSmoothVectors

universe uA uE

variable {A : Type uA} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [FiniteDimensional ℝ A] {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] (R : Aˣ →* (E →L[ℂ] E))

local notation "I" => 𝓘(ℝ, A)
local notation "D" => DerivativeSmoothVectors I R
local notation "ε₀" => derivativeCLM I R []

/-- The norm closure of a closed invariant smooth subspace recovers that subspace
as its genuine smooth carrier via the bounded inclusion. -/
def SmoothInvariantBanachSubspaceStatement : Prop :=
  have := ‹FiniteDimensional ℝ A›;
  have := ‹CompleteSpace E›;
  IsContinuousRepresentation R →
    ∀ W : Submodule ℂ D, IsClosed (W : Set D) →
      ∀ (hWG : ∀ (g : Aˣ) (v : D), v ∈ W → representation I R g v ∈ W),
        let U := smoothNormClosure R W
        let S := banachRestriction R U (smoothNormClosure_invariant R W hWG)
        IsContinuousRepresentation S ∧
        ∃ T : DerivativeSmoothVectors I S →L[ℂ] D,
          IsClosedEmbedding T ∧ T.toLinearMap.range = W ∧
          (∀ g v, T (representation I S g v) = representation I R g (T v)) ∧
          ∀ v, ε₀ (T v) = (derivativeCLM I S [] v : E)

theorem smoothInvariantBanachSubspace : SmoothInvariantBanachSubspaceStatement R := by
  intro hR W hW hWG U S
  have hU : IsClosed (U : Set E) := inferInstance
  obtain ⟨hS, T, hT, hTrange, hTG, hTε⟩ :=
    smoothBanachRestriction R U (smoothNormClosure_invariant R W hWG) hR hU
  refine ⟨hS, T, hT, hTrange.trans ?_, hTG, hTε⟩
  exact (smoothClosedInvariantSaturation R hR W hW hWG).symm

end Langlands.Archimedean.DerivativeSmoothVectors
