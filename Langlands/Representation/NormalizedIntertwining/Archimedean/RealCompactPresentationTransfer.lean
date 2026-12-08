import Langlands.Representation.NormalizedIntertwining.Archimedean.Basic

/-!
# Transfer from fixed real compact coordinates

An entire numerator in fixed compact coordinates gives a meromorphic
presentation if its cleared comparison with a presentation holds on the chart.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A cleared comparison on the compact chart promotes an entire scalar and
a weakly entire family of linear maps in fixed coordinates to a regular
presentation at any nonzero value of that scalar. -/
def RealCompactPresentationTransferStatement : Prop :=
  ∀ (N : ℕ) (B : BlockShape N) (π : Blocks ℝ B)
    (σ : Equiv.Perm (Fin B.length))
    (P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (x s : Fin B.length → ℂ) (d : (Fin B.length → ℂ) → ℂ)
    (T : (Fin B.length → ℂ) → inducedKFinite π x →ₗ[ℂ]
      inducedKFinite (permutedBlocks σ π) (permutedParameter σ x)),
    Differentiable ℂ d → d s ≠ 0 →
    (∀ f (ℓ : Module.Dual ℂ (inducedKFinite (permutedBlocks σ π) (permutedParameter σ x))),
      Differentiable ℂ (fun t => ℓ (T t f))) →
    (∀ t f, P.den t • compactRestriction (T t f) =
      d t • P.chartNumerator t (compactRestriction f)) →
    ∃ R : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ),
      R.IsRegularAt s ∧ ∀ t, P.den t • R.num t = R.den t • P.num t

end Langlands.NormalizedIntertwining.Archimedean
