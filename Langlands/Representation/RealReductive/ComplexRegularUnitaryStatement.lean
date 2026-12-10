import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs

/-!
# Unitary representations of `GL_n(ℂ)` with a regular integral infinitesimal character

For a strictly decreasing weight `κ`, the unitary irreducible representations of `GL_n(ℂ)`
with the infinitesimal character of the weight `(-w₀κ, κ)` of `𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)` form one
unitary equivalence class, and this class is stable under every involution
`θ(g) = (J g* J)⁻¹` with `J` Hermitian (Tadić's classification of the unitary dual of
`GL_n(ℂ)`, in the form of Badulescu–Renard 2010, Theorem 7.2 and Proposition 9.1).
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace

set_option autoImplicit false

/-- **Unitary representations of `GL_n(ℂ)` with a regular integral infinitesimal character**
(Badulescu–Renard 2010, §7.1, Theorem 7.2, and Proposition 9.1, the unitary dual of
`GL_n(ℂ)`; Clozel 1991, §3.2, (3.3)–(3.5), printed p. 109, describes the representation of
(1) as unitarily induced from unitary characters of the diagonal torus). Let
`κ : Fin n → ℤ` be strictly decreasing and `wt = (-w₀κ, κ)` (`baseChangeWeight κ`). Then
(1) some unitary irreducible representation of `GL_n(ℂ)` has the infinitesimal character of
highest weight `wt`;
(2) any two such representations are unitarily equivalent;
(3) for every Hermitian matrix `J` such that `σ(X) = J X* J` is an involution, and
`θ(g) = σ(g)⁻¹`, every such representation `P` is unitarily equivalent to `P ∘ θ`: there is a
unitary `U` with `U P(g) = P(θ g) U`. -/
def ComplexRegularUnitaryStatement (n : ℕ) : Prop :=
  ∀ κ : Fin n → ℤ, StrictAnti κ →
    (∃ P : ComplexGroupRepresentation n,
      HasInfinitesimalCharacterOfWeight P.lie (baseChangeWeight κ)) ∧
    (∀ P P' : ComplexGroupRepresentation n,
      HasInfinitesimalCharacterOfWeight P.lie (baseChangeWeight κ) →
      HasInfinitesimalCharacterOfWeight P'.lie (baseChangeWeight κ) →
      ∃ U : P.Space ≃ₗᵢ[ℂ] P'.Space, ∀ (g : ComplexGroup n) (x : P.Space),
        U (P.action g x) = P'.action g (U x)) ∧
    (∀ (σ : AlgebraInvolution ℝ (MatrixAlgebra n)) (J : Matrix (Fin n) (Fin n) ℂ),
      star J = J → (∀ X : MatrixAlgebra n, σ X () = J * star (X ()) * J) →
      ∀ P : ComplexGroupRepresentation n,
        HasInfinitesimalCharacterOfWeight P.lie (baseChangeWeight κ) →
        ∃ U : P.Space ≃ₗᵢ[ℂ] P.Space, ∀ (g : ComplexGroup n) (x : P.Space),
          U (P.action g x) = P.action (σ.inverseUnits g) (U x))

end Langlands.RealReductive
