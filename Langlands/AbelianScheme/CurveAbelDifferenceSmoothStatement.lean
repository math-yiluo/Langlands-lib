import Langlands.AbelianScheme.CurveAbelDifference

/-! # Smoothness of the Abel difference map of a curve in large degree -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory

namespace Langlands.AbelianScheme

/-- **The Abel difference map is smooth and surjective in large degree.** Let
`c : C ⟶ Spec k` be a smooth proper geometrically connected curve over a field and `J` a
`k`-scheme representing the degree-zero Picard functor `Pic^0_{C/k}` by `r`. There is `d₀` such
that for every `d ≥ d₀` and every `k`-scheme `H` representing `Hilb^d_{C/k}` by `e`, the Abel
difference map `curveAbelDifferenceMap c r e : H ×_k H ⟶ J`, `(D, E) ↦ [𝒪(D) ⊗ 𝒪(E)⁻¹]`, is
smooth and surjective (Milne, *Jacobian varieties*, Remark 5.6(c); one may take
`d₀ = 2g - 1`). -/
def CurveAbelDifferenceSmoothStatement : Prop :=
  ∀ (k : Type u) [Field k] (C : Scheme.{u}) (c : C ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyConnected c]
    (J : Over (Spec (.of k))) (r : (picardFunctorDegree c 0).obj.RepresentableBy J),
    ∃ d₀ : ℕ, ∀ d, d₀ ≤ d → ∀ (H : Over (Spec (.of k)))
      (e : (hilbertPresheaf c d).RepresentableBy H),
      Smooth (curveAbelDifferenceMap c r e).left ∧ Surjective (curveAbelDifferenceMap c r e).left

end Langlands.AbelianScheme
