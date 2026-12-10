import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs

/-!
# Intertwiners of a unitary representation of `GL_n(ℂ)` with its twist by an involution

For a unitary irreducible representation `P` of `GL_n(ℂ)` and the involution
`θ(g) = σ(g)⁻¹` of an involution `σ` of `M_n(ℂ)`, the bounded operators `A` with
`A P(g) = P(θ g) A` are the multiples of one such operator `I` with `I² = 1`, as soon as one
of them is nonzero (Schur's lemma for unitary representations, Wallach 1988, 1.2.1).
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace

set_option autoImplicit false

/-- **Intertwiners with the twist by an involution are scalar multiples of an involutive
one** (Schur's lemma for unitary representations, Wallach 1988, 1.2.1, printed pp. 20–21;
Clozel 1991, §3.2, printed p. 110, for the operator `I_θ`). Let `σ` be an involution of
`M_n(ℂ)` and `θ(g) = σ(g)⁻¹` (`σ.inverseUnits`), and let `P` be a unitary irreducible
representation of `GL_n(ℂ)` with a nonzero bounded `A` such that `A P(g) = P(θ g) A`. Then
there is a bounded `I` with `I P(g) = P(θ g) I` and `I² = 1` such that every bounded `A` with
`A P(g) = P(θ g) A` is `c I` for some `c ∈ ℂ`. -/
def TwistedIntertwinerScalarStatement (n : ℕ) : Prop :=
  ∀ (σ : AlgebraInvolution ℝ (MatrixAlgebra n)) (P : ComplexGroupRepresentation n),
    (∃ A : P.Space →L[ℂ] P.Space, A ≠ 0 ∧
      ∀ g : ComplexGroup n, A ∘L P.action g = P.action (σ.inverseUnits g) ∘L A) →
    ∃ I : P.Space →L[ℂ] P.Space,
      (∀ g : ComplexGroup n, I ∘L P.action g = P.action (σ.inverseUnits g) ∘L I) ∧
      I ∘L I = ContinuousLinearMap.id ℂ P.Space ∧
      ∀ A : P.Space →L[ℂ] P.Space,
        (∀ g : ComplexGroup n, A ∘L P.action g = P.action (σ.inverseUnits g) ∘L A) →
        ∃ c : ℂ, A = c • I

end Langlands.RealReductive
