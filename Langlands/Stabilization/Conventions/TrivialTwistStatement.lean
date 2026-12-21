import Langlands.Stabilization.Conventions.LeviQuotient
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Weight

/-! # Statement: the Levi spaces and determinants at the trivial twist

At `θ = 1` the twisted spaces of Arthur, *The endoscopic classification of representations*,
§3.1, pp. 124–126, and of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.5.1, pp. 1205–1206, become the ordinary ones: `a_G = a_{G⁰}`, `a_M^G = a_M^{G⁰}`,
the factor `j(G̃)` is `1`, and Arthur's determinant on `a_M^G` is the ordinary determinant on
`a_M^{G⁰}`.
-/

set_option autoImplicit false

namespace Langlands.Stabilization.Conventions

open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

universe u

/-- For every finite-dimensional `S : TwistedLeviSpaces V` whose automorphism `Ad(θ)` of
`a_{G⁰}` is the identity:

1. `a_G = a_{G⁰}` (`S.fixedSpace = S.center`);
2. `a_{G⁰}^G = 0` (`S.thetaRelative = ⊥`);
3. `a_M^G = a_M^{G⁰}` (`S.arthurRelative = S.relative`);
4. `det(Ad(θ) − 1 | a_{G⁰}/a_G) = 1`, so Mœglin–Waldspurger's `j(G̃)` is `1`;
5. `det(Ad(θ) − 1)` on its image `a_{G⁰}^G` is `1`, so the factor of Arthur (3.2.5) is `1`;
6. for every `w` with `S.IsWeylAction w`, `det(w − 1)_{a_M^G} = det(w − 1)_{a_M^{G⁰}}`.

The restricted and induced maps take their invariance proofs as hypotheses. -/
def TrivialTwistDeterminantStatement : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (S : TwistedLeviSpaces V), S.theta = LinearEquiv.refl ℝ S.center →
    S.fixedSpace = S.center ∧
    S.thetaRelative = ⊥ ∧
    S.arthurRelative = S.relative ∧
    (∀ hK : LinearMap.ker (S.theta.toLinearMap - 1) ≤
        (LinearMap.ker (S.theta.toLinearMap - 1)).comap (S.theta.toLinearMap - 1),
      quotientDet (LinearMap.ker (S.theta.toLinearMap - 1)) (S.theta.toLinearMap - 1) hK = 1) ∧
    (∀ h₃ : ∀ x ∈ LinearMap.range (S.theta.toLinearMap - 1),
        (S.theta.toLinearMap - 1) x ∈ LinearMap.range (S.theta.toLinearMap - 1),
      LinearMap.det ((S.theta.toLinearMap - 1).restrict h₃) = 1) ∧
    ∀ w : V →ₗ[ℝ] V, S.IsWeylAction w →
      ∀ (h₁ : ∀ x ∈ S.arthurRelative, (w - 1) x ∈ S.arthurRelative)
        (h₂ : ∀ x ∈ S.relative, (w - 1) x ∈ S.relative),
        LinearMap.det ((w - 1).restrict h₁) = LinearMap.det ((w - 1).restrict h₂)

end Langlands.Stabilization.Conventions
