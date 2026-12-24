import Langlands.LinearAlgebra.GMFamiliesFaces
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Smooth coefficients in Arthur's face expansion -/

noncomputable section

open Classical Langlands.GMFamily
open scoped ContDiff

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- The quotient of ordinary theta factors extends smoothly, with its
restriction to any intermediate face given by the same quotient there. -/
def PrimeFaceWeightStatement
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E) : Prop :=
  IsRootSet R → IsLeviSpace R a →
  ∀ P ∈ parabolics R a, ∀ K ∈ faces R a, K ⊆ P →
    ∃ W : StrongDual ℝ a → ℂ, ContDiff ℝ ∞ W ∧
      (K = P → W = theta a P) ∧
      (∀ Λ, theta a P Λ = theta a (P ∩ leviRoots R K) Λ * W Λ) ∧
      (∀ i : simpleRoots a P, i ∉ faceIndices a P K →
        ∀ Λ : StrongDual ℝ a, Λ i = 0 → W Λ = 0) ∧
      ∀ Q ∈ faces R a, K ⊆ Q → Q ⊆ P → ∀ Λ : StrongDual ℝ a,
        let b := faceSpace R a Q
        let μ := restrictParam a b Λ
        theta b Q μ = theta b (Q ∩ leviRoots R K) μ * W (paramProj a b Λ)

#check PrimeFaceWeightStatement

end Langlands.Stabilization.Local.WeightedReal
