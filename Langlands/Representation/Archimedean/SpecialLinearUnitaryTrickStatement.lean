import Langlands.Representation.Archimedean.SpecialUnitaryRegularCohomologyStatement

/-!
# Weyl's unitary trick for `𝔰𝔩_n(ℂ)`

This file states that every irreducible finite-dimensional representation `σ` of `𝔰𝔩_n(ℂ)`
admits a positive definite Hermitian form `⟨·, ·⟩` for which the compact real form
`𝔰𝔲(n) = {X ∈ 𝔰𝔩_n(ℂ) | Xᴴ = -X}` acts by skew-Hermitian operators:
`⟨σ(X) u, w⟩ + ⟨u, σ(X) w⟩ = 0` for `X ∈ 𝔰𝔲(n)` (`SpecialLinearUnitaryTrickStatement`).

This is Weyl's unitary trick: `σ` restricts to a representation of `𝔰𝔲(n)`, which integrates
to the simply connected compact group `SU(n)`, and averaging any inner product over `SU(n)`
gives an `SU(n)`-invariant one (Hall, *Lie Groups, Lie Algebras, and Representations*,
2nd ed., Theorem 5.6, Proposition 13.11, the proof of Theorem 4.28, and Proposition 4.8).
The file does not prove the statement. See `SpecialLinearUnitaryTrickStatement.md`.
-/

noncomputable section

open scoped Matrix

set_option autoImplicit false

namespace Langlands.Archimedean

open LieAlgebra.SpecialLinear (sl)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Weyl's unitary trick for `𝔰𝔩_n(ℂ)`.** Every irreducible finite-dimensional complex
representation `σ` of `𝔰𝔩_n(ℂ)` on `F` admits a positive definite Hermitian form `h` (an
inner product, conjugate-linear in the first argument) for which every `X ∈ 𝔰𝔲(n)`, that is
every trace-zero `X` with `Xᴴ = -X`, acts by a skew-Hermitian operator:
`h(σ(X) u, w) + h(u, σ(X) w) = 0`. -/
def SpecialLinearUnitaryTrickStatement : Prop :=
  ∀ (n : ℕ) {F : Type} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (σ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ F), IsIrreducibleLieRepresentation σ →
  ∃ h : InnerProductSpace.Core ℂ F, ∀ X : sl (Fin n) ℂ,
    (X : Matrix (Fin n) (Fin n) ℂ)ᴴ = -(X : Matrix (Fin n) (Fin n) ℂ) →
      ∀ u w : F, h.inner (σ X u) w + h.inner u (σ X w) = 0

end Langlands.Archimedean
