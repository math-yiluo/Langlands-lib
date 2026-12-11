import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs
import Langlands.Representation.Archimedean.GLTensorPRVStatement
import Langlands.Representation.RealReductive.DiracWeightInequalityStatement

/-!
# The Dirac inequality for `GL_n(ℂ)` on lowest `U(n)`-types

Let `ρ` be a representation of `𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)` (the complexification of the real Lie
algebra `𝔤𝔩_n(ℂ)` of `GL_n(ℂ)`, through `X ↦ (X, X̄)`) on a complex inner product space `V`,
such that every `X ∈ 𝔤𝔩_n(ℂ)` acts by the skew-Hermitian operator `ρ(X, X̄)` (as on the
`U(n)`-finite vectors of a unitary representation). Suppose the Casimir elements
`C_b = ∑_{p,q} E_pq E_qp` of the two factors act by real scalars `c_false`, `c_true`. The
complexification of `𝔲(n)` acts through `Z ↦ ρ(Z, -Zᵀ)`. If a finite-dimensional subspace
stable under this action contains a highest weight vector of weight `η ∈ ℝⁿ` (for the upper
triangular Borel subalgebra), and `τ` sorts `η - ρ_c` decreasingly, where
`ρ_c = ((n-1)/2, …, -(n-1)/2)`, then
`2 (c_false + c_true) + 4 ‖ρ_c‖² ≤ ‖(η - ρ_c)∘τ + ρ_c‖²`.

This is Parthasarathy's Dirac inequality (Parthasarathy 1972; Borel–Wallach 2000, II.6.11 and
the proof of II.6.12, printed pp. 46–47) for the Cartan decomposition
`𝔤𝔩_n(ℂ) = 𝔲(n) ⊕ i𝔲(n)` with the form `B(X, Y) = Re tr(XY)`, evaluated on the highest weight
vector of weight `(η - ρ_c)∘τ` in `W ⊗ S` (`S` the spin module) given by
Parthasarathy–Ranga Rao–Varadarajan 1967, Corollary 1 to Theorem 2.1 (printed p. 394).

This file states the result and does not prove it.
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.RealReductive.Dirac
open scoped InnerProductSpace

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

/-- The Casimir element `∑_{p,q} E_pq E_qp` of the factor `b` of `𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)` (the
factors indexed by `Bool`) acting through `ρ`. -/
def factorCasimir {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ Module.End ℂ V) (b : Bool) : Module.End ℂ V :=
  ∑ p : Fin n, ∑ q : Fin n,
    ρ (HarrisUnitaryLieAlgebra.mk (Pi.single b (Matrix.single p q 1))) *
      ρ (HarrisUnitaryLieAlgebra.mk (Pi.single b (Matrix.single q p 1)))

/-- The element `(Z, -Zᵀ)` of `𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)`: for skew-Hermitian `Z` this is the
complexification `(Z, Z̄)`, so `Z ↦ (Z, -Zᵀ)` is the complex-linear extension of the embedding
of `𝔲(n)`. -/
def compactPair {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) : HarrisUnitaryLieAlgebra n Bool :=
  HarrisUnitaryLieAlgebra.mk fun b => if b then -Z.transpose else Z

/-- **The Dirac inequality for `GL_n(ℂ)` on highest weight vectors of `U(n)`-types.** Let
`ρ` be a representation of `𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)` on a complex inner product space `V` such that
`ρ(X, X̄)` is skew-Hermitian for every `X ∈ 𝔤𝔩_n(ℂ)`, and such that the Casimir elements of the
factors `false` and `true` act by real scalars `c₀` and `c₁`. Let `W` be a finite-dimensional
subspace stable under `ρ(Z, -Zᵀ)` for all `Z`, containing a highest weight vector of real
weight `η` for the action `Z ↦ ρ(Z, -Zᵀ)`, and let `τ` be a permutation such that
`(η - ρ_c)∘τ` decreases, where `ρ_c = glRho n`. Then
`2 (c₀ + c₁) + 4 ∑_p ρ_c(p)² ≤ ∑_p ((η - ρ_c)(τ p) + ρ_c(p))²`. -/
def ComplexDiracBoundStatement : Prop :=
  ∀ (n : ℕ) (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ Module.End ℂ V),
    (∀ (X : MatrixAlgebra n) (v w : V),
      ⟪ρ (complexification X) v, w⟫_ℂ = -⟪v, ρ (complexification X) w⟫_ℂ) →
    ∀ c₀ c₁ : ℝ, factorCasimir ρ false = (c₀ : ℂ) • 1 → factorCasimir ρ true = (c₁ : ℂ) • 1 →
    ∀ W : Submodule ℂ V, FiniteDimensional ℂ W →
      (∀ (Z : Matrix (Fin n) (Fin n) ℂ), ∀ w ∈ W, ρ (compactPair Z) w ∈ W) →
    ∀ (η : Fin n → ℝ) (v : V), v ∈ W →
      Langlands.Archimedean.GLPRV.IsHighestWeightVector (fun Z => ρ (compactPair Z))
        (fun p => ((η p : ℝ) : ℂ)) v →
    ∀ τ : Equiv.Perm (Fin n), Antitone (fun p => η (τ p) - glRho n (τ p)) →
      2 * (c₀ + c₁) + 4 * ∑ p, glRho n p ^ 2 ≤
        ∑ p, (η (τ p) - glRho n (τ p) + glRho n p) ^ 2

end Langlands.RealReductive
