import Langlands.Representation.RealReductive.UnitaryCartan.TorusSchurCompleteness

/-!
# Orthogonality and growth of the Schur functions on the compact torus

For the Schur functions `torusSchurValue ι n λ` of families of integral weights on the angle
coordinates of the diagonal torus of `∏_{i ∈ ι} U(n)`, this file states Weyl's orthogonality
relations for the measure `|V(θ)|² dθ` on the period box (`TorusSchurOrthogonalityStatement`) and
polynomial bounds in the weights for all derivatives (`TorusSchurDerivativeBoundStatement`). It
does not prove the statements.
-/

namespace Langlands.RealReductive

open MeasureTheory

noncomputable section

variable (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ)

/-- **Weyl's orthogonality relations on the torus.** For families `λ`, `μ` of non-increasing
integral weights,
`∫_{[0, 2π)^{ι × Fin n}} |V(θ)|² s_λ(θ) conj(s_μ(θ)) dθ = (n!)^{|ι|} (2π)^{|ι| n}` if `λ = μ`,
and `0` otherwise, where `V` is the Vandermonde product `vandermonde ι n`. -/
def TorusSchurOrthogonalityStatement : Prop :=
  ∀ lam mu : ι → Fin n → ℤ, (∀ i, Antitone (lam i)) → (∀ i, Antitone (mu i)) →
    ∫ θ in unitaryAngleBox ι n, ((‖vandermonde ι n θ‖ ^ 2 : ℝ) : ℂ) *
        torusSchurValue ι n lam θ * starRingEnd ℂ (torusSchurValue ι n mu θ) =
      if lam = mu then
        (Nat.factorial n : ℂ) ^ Fintype.card ι * (2 * Real.pi : ℂ) ^ (Fintype.card ι * n)
      else 0

/-- **Polynomial growth of the Schur functions and their derivatives.** For every order `k`
there are `C` and `d` such that, for every family `λ` of non-increasing integral weights and
every `θ`, the `k`-th derivative of `θ ↦ s_λ(θ)` has norm at most
`C (1 + ∑_{i, a} |λ_{i a}|)^d`. -/
def TorusSchurDerivativeBoundStatement : Prop :=
  ∀ k : ℕ, ∃ (C : ℝ) (d : ℕ), ∀ lam : ι → Fin n → ℤ, (∀ i, Antitone (lam i)) →
    ∀ θ : TorusAngles ι n,
      ‖iteratedFDeriv ℝ k (torusSchurValue ι n lam) θ‖ ≤
        C * (1 + ∑ i, ∑ a, |(lam i a : ℝ)|) ^ d

end

end Langlands.RealReductive
