import Langlands.Stabilization.Conventions.LeviQuotient
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Weight

/-! # Statement: Arthur's determinants on subspaces against Mœglin–Waldspurger's on quotients

Arthur, *The endoscopic classification of representations*, §3.1, pp. 124–126, takes
`det(w − 1)` on the subspace `a_M^G` of `a_M`; Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, X.5.1, pp. 1205–1206, take `det(u − 1)` on the quotient `𝔞_M/𝔞_G`
and the factor `j(G̃) = |det(1 − θ | 𝔞_G/𝔞_{G̃})|` (VI.6.2, p. 706), written with the Library's
`Langlands.TraceFormula.TwistedDiscrete.ProperLevi.quotientDet`.
-/

set_option autoImplicit false

namespace Langlands.Stabilization.Conventions

open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

universe u

/-- For every finite-dimensional `S : TwistedLeviSpaces V` such that `a_{G⁰}` is the direct sum
of the image and the kernel of `Ad(θ) − 1` (as when `Ad(θ)` is semisimple), and every `w` with
`S.IsWeylAction w`:

1. `a_M = a_M^G ⊕ a_G`, with `a_G = S.fixedSpace`;
2. `w − 1` preserves `a_G` and `a_{G⁰}`;
3. `det(w − 1)_{a_M^G} = det(w − 1 | a_M/a_G)` (Arthur's subspace against the quotient by the
   fixed space);
4. `det(w − 1)_{a_M^{G⁰}} = det(w − 1 | a_M/a_{G⁰})` (Kottwitz–Shelstad's subspace against
   Mœglin–Waldspurger's `𝔞_M/𝔞_G`);
5. `det(Ad(θ) − 1)` on its image `a_{G⁰}^G` equals `det(Ad(θ) − 1 | a_{G⁰}/a_G)`, whose absolute
   value is Mœglin–Waldspurger's `j(G̃) = |det(1 − θ | 𝔞_G/𝔞_{G̃})|`.

The restricted maps take their invariance proofs as hypotheses. -/
def ArthurMWDeterminantStatement : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (S : TwistedLeviSpaces V) (w : V →ₗ[ℝ] V), S.IsWeylAction w →
    IsCompl (LinearMap.range (S.theta.toLinearMap - 1))
      (LinearMap.ker (S.theta.toLinearMap - 1)) →
    IsCompl S.arthurRelative S.fixedSpace ∧
    S.fixedSpace ≤ S.fixedSpace.comap (w - 1) ∧
    S.center ≤ S.center.comap (w - 1) ∧
    ∀ (h₁ : ∀ x ∈ S.arthurRelative, (w - 1) x ∈ S.arthurRelative)
      (h₂ : ∀ x ∈ S.relative, (w - 1) x ∈ S.relative)
      (h₃ : ∀ x ∈ LinearMap.range (S.theta.toLinearMap - 1),
        (S.theta.toLinearMap - 1) x ∈ LinearMap.range (S.theta.toLinearMap - 1))
      (hF : S.fixedSpace ≤ S.fixedSpace.comap (w - 1))
      (hC : S.center ≤ S.center.comap (w - 1))
      (hK : LinearMap.ker (S.theta.toLinearMap - 1) ≤
        (LinearMap.ker (S.theta.toLinearMap - 1)).comap (S.theta.toLinearMap - 1)),
      LinearMap.det ((w - 1).restrict h₁) = quotientDet S.fixedSpace (w - 1) hF ∧
      LinearMap.det ((w - 1).restrict h₂) = quotientDet S.center (w - 1) hC ∧
      LinearMap.det ((S.theta.toLinearMap - 1).restrict h₃) =
        quotientDet (LinearMap.ker (S.theta.toLinearMap - 1)) (S.theta.toLinearMap - 1) hK

end Langlands.Stabilization.Conventions
