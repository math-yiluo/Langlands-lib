import Langlands.Endoscopy.ArthurExtensionStatement
import Langlands.Endoscopy.TwistedGL.LanglandsProjection

/-! # Arthur's extension from the standard projection -/

namespace Langlands.Endoscopy.TwistedGL

open Whittaker

universe uG uV

/-- The involution on the quotient induced by the Whittaker-normalized twist
on the standard module, characterized using every projection. -/
def IsArthurDescent {G : Type uG} [Group G] {V W : Type uV}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {θ : G ≃* G} {I : Representation ℂ G V} (π : Representation ℂ G W)
    {N : Subgroup G} {χ : N →* ℂˣ} {Ω : functionals N χ I}
    (T : WhittakerTwist θ I Ω) (A : W ≃ₗ[ℂ] W) : Prop :=
  Function.Involutive A ∧
    (∀ g y, A (π g y) = π (θ g) (A y)) ∧
    ∀ (r : I.IntertwiningMap π) x, A (r x) = r (T.op x)

/-- Existence and uniqueness for a standard projection, with a test for
equality of operators on its target using that single projection. -/
def StandardDescentStatement : Prop :=
  ∀ {G : Type uG} [Group G] {V W : Type uV}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {θ : G ≃* G} {I : Representation ℂ G V} {π : Representation ℂ G W}
    {N : Subgroup G} {χ : N →* ℂˣ} {Ω : functionals N χ I}
    (T : WhittakerTwist θ I Ω), Function.Involutive T.op →
    ∀ q : I.IntertwiningMap π, IsStandardProjection q →
    (∃! A, IsArthurDescent π T A) ∧
    ∀ A, IsArthurDescent π T A → ∀ D : W → W,
      (∀ x, D (q x) = q (T.op x)) ↔ D = ⇑A

end Langlands.Endoscopy.TwistedGL
