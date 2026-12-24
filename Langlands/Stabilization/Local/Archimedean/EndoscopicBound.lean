import Langlands.Stabilization.Local.Archimedean.DiscriminantBound

/-! # Bounds for endoscopic weighted orbital integrals, MW IX.3.4

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.3.4,
printed pp. 1023–1025. Near `η ∈ T̃(ℝ)`, MW write `∂_U I^{K G̃, E}_{K M̃}(exp(X) η, f)` as a finite
sum, over elliptic endoscopic data `M'ᵢ` of `M̃` and over `s̃`, of factors times derivatives of
stable integrals of the groups `G'(s̃)` at `exp(ξᵢ(X)) ε₁(s̃)`. By Lemma IX.3.3 each stable term
is bounded by a negative power of `D^{G'(s̃)_ε}(ξᵢ(X))`. Through `ξᵢ` the roots of `G'(s̃)_ε` are
rational multiples of roots of `G_η`, so near `0` that discriminant is bounded below by a
constant times `D^{G_η}(X)`.

Here, as in `Langlands.Stabilization.Local.Archimedean.DiscriminantBound`, `X` ranges over a
finite-dimensional real normed space `E`, and the roots of the groups `G'(s̃)_ε` are read in the
coordinates `X` through the isomorphisms `ξᵢ`. -/

noncomputable section

namespace Langlands.Stabilization.Local.Archimedean

universe u v

/-- Every root of `R'` is a nonzero real multiple of a root of `R`, injectively: there are a
map `ι`, injective on `R'` with values in `R`, and reals `r β ≠ 0` with `β = r β • ι β`. -/
def RootsDominated {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R' R : Finset (E →ₗ[ℝ] ℂ)) : Prop :=
  ∃ (ι : (E →ₗ[ℝ] ℂ) → (E →ₗ[ℝ] ℂ)) (r : (E →ₗ[ℝ] ℂ) → ℝ), Set.InjOn ι R' ∧
    ∀ β ∈ R', ι β ∈ R ∧ r β ≠ 0 ∧ β = r β • ι β

/-- The deduction of IX.3.4 for one function: on a bounded set `u`, let `φ = ∑ᵢ bᵢ ψᵢ` on the
regular points, where each `bᵢ` is bounded on `u ∩ reg` and each `ψᵢ` is bounded with exponent
`Nᵢ` for roots `Rᵢ` dominated by `R`. Then `φ` is bounded for `R` with every exponent `N` that
is at least every `Nᵢ`. -/
def EndoscopicTransferStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (u reg : Set E), Bornology.IsBounded u →
    ∀ (R : Finset (E →ₗ[ℝ] ℂ)) (n : ℕ) (Rs : Fin n → Finset (E →ₗ[ℝ] ℂ))
      (b ψ : Fin n → E → ℂ) (φ : E → ℂ) (N : ℕ) (Ns : Fin n → ℕ),
    (∀ i, Ns i ≤ N) → (∀ i, RootsDominated (Rs i) R) →
    (∀ i, ∃ T : ℝ, ∀ X ∈ u ∩ reg, ‖b i X‖ ≤ T) →
    (∀ i, IsBoundedWithExponent u reg (Rs i) (Ns i) (ψ i)) →
    (∀ X ∈ u ∩ reg, φ X = ∑ i, b i X * ψ i X) →
    IsBoundedWithExponent u reg R N φ

/-- The expansion of IX.3.4 in the coordinates `X ∈ E`, with `R` the roots of `G_η`. For an
operator `U : Operator` (an element of `Sym(t)`), `endoscopic U` is the set of the functions
`X ↦ ∂_U I^{K G̃, E}_{K M̃}(exp(X) η, f)` for all test functions `f`. For each `U` there are
finitely many terms `i` (pairs of an endoscopic datum `M'` of `M̃` and an `s̃`), with:
* a set `Rs i` of roots dominated by `R` (the roots of `G'(s̃)_ε` composed with `ξ`);
* a set `A i` of functions (the functions `X ↦ ∂_{U'} S^{G̃'₁(s̃)}(exp(ξ(X)) ε₁(s̃), f')` for an
  operator `U'` determined by `U`), bounded for `Rs i` with one exponent for all of them, as
  Lemma IX.3.3 for `G'(s̃)` gives;
* a factor `b i` bounded on `u ∩ reg` (a constant times the inverse of a transfer factor times
  `τ(s̃, ξ(X))`).
The data do not depend on `f`, and each function of `endoscopic U` is `∑ᵢ bᵢ ψᵢ` on `u ∩ reg`
with `ψᵢ ∈ A i`. -/
structure EndoscopicExpansion (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u reg : Set E) (R : Finset (E →ₗ[ℝ] ℂ)) where
  Operator : Type v
  endoscopic : Operator → Set (E → ℂ)
  expansion : ∀ U : Operator, ∃ (n : ℕ) (Rs : Fin n → Finset (E →ₗ[ℝ] ℂ))
    (A : Fin n → Set (E → ℂ)) (b : Fin n → E → ℂ),
    (∀ i, RootsDominated (Rs i) R) ∧ (∀ i, ∃ T : ℝ, ∀ X ∈ u ∩ reg, ‖b i X‖ ≤ T) ∧
    (∀ i, IsUniformlyDiscriminantBounded u reg (Rs i) (A i)) ∧
    ∀ φ ∈ endoscopic U, ∃ ψ : Fin n → E → ℂ, (∀ i, ψ i ∈ A i) ∧
      ∀ X ∈ u ∩ reg, φ X = ∑ i, b i X * ψ i X

/-- Lemma IX.3.4 from the expansion: for every operator `U`, the endoscopic functions for `U`
are bounded by negative powers of the discriminant of `R` with one exponent. -/
def EndoscopicExpansionBoundStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (u reg : Set E), Bornology.IsBounded u → ∀ (R : Finset (E →ₗ[ℝ] ℂ))
    (S : EndoscopicExpansion.{u,v} E u reg R) (U : S.Operator),
    IsUniformlyDiscriminantBounded u reg R (S.endoscopic U)

/-- The two statements of the module. -/
def EndoscopicBoundStatement : Prop :=
  EndoscopicTransferStatement.{u} ∧ EndoscopicExpansionBoundStatement.{u,v}

end Langlands.Stabilization.Local.Archimedean
