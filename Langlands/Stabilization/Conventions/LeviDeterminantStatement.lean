import Langlands.Stabilization.Conventions.LeviDeterminant

/-! # Statement: Arthur's and Kottwitz–Shelstad's determinants `det(w − 1)`

Arthur, *The endoscopic classification of representations*, §3.2, p. 136: with the Haar
measures of Kottwitz–Shelstad, the determinant of `w − 1` in the discrete part (3.1.1) would be
taken on `a_M^{G⁰}` rather than on `a_M^G`, and the factor `|π₀(κ_G)|⁻¹` of (3.2.4) is
`|det(Ad(θ) − 1)_{a_{G⁰}^G}|⁻¹` by (3.2.5). The statement below is the linear algebra relating
the two determinants.
-/

set_option autoImplicit false

namespace Langlands.Stabilization.Conventions

universe u

/-- For `w` induced by an element of Arthur's Weyl set `W(M)`: `a_M^G = a_M^{G⁰} ⊕ a_{G⁰}^G`,
both summands and `a_M^G` are stable under `w − 1`, and
`det(w − 1)_{a_M^G} = det(w − 1)_{a_M^{G⁰}} · det(Ad(θ) − 1)_{a_{G⁰}^G}`. -/
def ArthurKSDeterminantStatement : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (S : TwistedLeviSpaces V) (w : V →ₗ[ℝ] V), S.IsWeylAction w →
    S.arthurRelative = S.relative ⊔ S.thetaRelative ∧
    Disjoint S.relative S.thetaRelative ∧
    (∀ x ∈ S.arthurRelative, (w - 1) x ∈ S.arthurRelative) ∧
    (∀ x ∈ S.thetaRelative, (w - 1) x ∈ S.thetaRelative) ∧
    ∀ (h₁ : ∀ x ∈ S.arthurRelative, (w - 1) x ∈ S.arthurRelative)
      (h₂ : ∀ x ∈ S.relative, (w - 1) x ∈ S.relative)
      (h₃ : ∀ x ∈ S.thetaRelative, (w - 1) x ∈ S.thetaRelative)
      (h₄ : ∀ x ∈ LinearMap.range (S.theta.toLinearMap - 1),
        (S.theta.toLinearMap - 1) x ∈ LinearMap.range (S.theta.toLinearMap - 1)),
      LinearMap.det ((w - 1).restrict h₁) =
          LinearMap.det ((w - 1).restrict h₂) * LinearMap.det ((w - 1).restrict h₃) ∧
        LinearMap.det ((w - 1).restrict h₃) =
          LinearMap.det ((S.theta.toLinearMap - 1).restrict h₄)

end Langlands.Stabilization.Conventions
