import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# The weight inequality for the Dirac inequality on `GL_n(ℂ)`

For a weight `λ ∈ ℝⁿ` whose consecutive entries differ by at least `2` and a permutation
`x ≠ 1`, let `η` be the decreasing rearrangement of `(λ_i + λ_{x(i)})_i`, let
`ρ = ((n-1)/2, (n-3)/2, …, -(n-1)/2)`, and let `γ = dom(η - ρ)` be the decreasing
rearrangement of `η - ρ`. Then `‖γ + ρ‖² < ‖2λ‖²`. For `x = 1` one has `η = 2λ` and
equality.

Application. If `λ = -w₀κ + ρ` with `κ` integral and strictly decreasing, then
`z ↦ z^{λ_i} z̄^{-λ_{x(i)}}` are characters of `ℂˣ` (the exponents `λ_i - λ_{x(i)}` and
`λ_i + λ_{x(i)}` are integers). The principal series of `GL_n(ℂ)` with these characters
has a lowest `U(n)`-type of highest weight `η`, and `(λ, -w₀λ)` is its infinitesimal
character. The weight `γ` is the highest weight of the component of `V_η ⊗ V_ρ` of
Parthasarathy–Ranga Rao–Varadarajan 1967, Corollary 1 to Theorem 2.1 (printed p. 394). This
is a representation of `𝔲(n)`, integrating to the spin double cover of `U(n)` when `γ` is
not integral; it occurs in the tensor product with the spin module. The intended use is
Parthasarathy's Dirac inequality for the Cartan decomposition `𝔤𝔩_n(ℂ) = 𝔲(n) ⊕ i𝔲(n)`
(the computation of Borel–Wallach 2000, II.6.11, printed p. 46), applied to a highest
weight vector of weight `γ` in `V ⊗ S` for a unitary Harish-Chandra module `V`: in the
normalization in which `x = 1` gives equality it requires `‖γ + ρ‖² ≥ ‖2λ‖²`, which the
inequality stated here violates when `x ≠ 1`. For connected semisimple groups with finite
centre the corresponding inequality is Vogan–Zuckerman 1984, Lemma 4.2 (printed p. 68);
`GL_n(ℂ)` is not of that kind, and the reductive form is the one needed here.

This file states the inequality and does not prove it.
-/

noncomputable section

namespace Langlands.RealReductive.Dirac

open Finset

set_option autoImplicit false

/-- The half sum of positive roots of `𝔤𝔩_n` for the upper triangular Borel subalgebra,
`ρ_p = (n - 1)/2 - p` for `p = 0, …, n - 1`. -/
def glRho (n : ℕ) (p : Fin n) : ℝ :=
  ((n : ℝ) - 1) / 2 - (p : ℝ)

/-- **The weight inequality.** Let `λ : Fin n → ℝ` satisfy `λ_i - λ_j ≥ 2 (j - i)` for
`i < j`, and let `x ≠ 1` be a permutation. Let `σ` be a permutation such that
`η_p = λ_{σ p} + λ_{x(σ p)}` is decreasing in `p` (so `η` is the decreasing rearrangement of
`(λ_i + λ_{x(i)})_i`), and `τ` a permutation such that `(η - ρ)_{τ p}` is decreasing in `p`
(so `γ_p = (η - ρ)_{τ p}` is the decreasing rearrangement of `η - ρ`). Then
`∑_p (γ_p + ρ_p)² < ∑_p (2 λ_p)²`. -/
def DiracWeightInequalityStatement : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℝ), (∀ i j : Fin n, i < j → 2 * ((j : ℝ) - (i : ℝ)) ≤ lam i - lam j) →
    ∀ x : Equiv.Perm (Fin n), x ≠ 1 →
    ∀ σ τ : Equiv.Perm (Fin n),
      Antitone (fun p => lam (σ p) + lam (x (σ p))) →
      Antitone (fun p => lam (σ (τ p)) + lam (x (σ (τ p))) - glRho n (τ p)) →
      ∑ p, (lam (σ (τ p)) + lam (x (σ (τ p))) - glRho n (τ p) + glRho n p) ^ 2 <
        ∑ p, (2 * lam p) ^ 2

end Langlands.RealReductive.Dirac
