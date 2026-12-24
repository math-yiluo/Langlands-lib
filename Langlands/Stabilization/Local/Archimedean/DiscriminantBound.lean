import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic

/-! # Bounds by negative powers of the discriminant, MW IX.3.2–3.3

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.3.2–3.3,
printed pp. 1021–1023. Near a semisimple element `η` of `T̃(ℝ)`, write points as `exp(X) η`
with `X` in a neighbourhood `u` of `0` in `𝔱^{θ,0}(ℝ)`. The weighted orbital integrals and their
derivatives are bounded by `c · D^{G_η}(X)^{-N}` (IX.3.2 (4), a lemma of Arthur). The stable
version (Lemma IX.3.3) follows from the recursion IX.3.3 (1), which writes the stable integral as
a weighted term minus a finite combination, with smooth factors, of stable integrals of
endoscopic groups `G'(s)`. The roots of `G'(s)_η` are among those of `G_η`.

Here `X` ranges over a finite-dimensional real normed space `E`, roots are `ℝ`-linear forms
`E → ℂ`, and the discriminant of a finite set `R` of roots is `∏_{α ∈ R} |α(X)|`. A bound
`|φ(X)| ≤ c D(X)^{-N}` is written multiplicatively as `|φ(X)| D(X)^N ≤ c`. -/

noncomputable section

namespace Langlands.Stabilization.Local.Archimedean

universe u v

/-- The discriminant `D_R(X) = ∏_{α ∈ R} |α(X)|` of a finite set of roots. -/
def rootDiscriminant {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Finset (E →ₗ[ℝ] ℂ)) (X : E) : ℝ :=
  ∏ α ∈ R, ‖α X‖

/-- `φ` is bounded on the regular points of `u` by a constant times `D_R^{-N}`: there is `c`
with `|φ(X)| D_R(X)^N ≤ c` for `X ∈ u ∩ reg`. -/
def IsBoundedWithExponent {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u reg : Set E) (R : Finset (E →ₗ[ℝ] ℂ)) (N : ℕ) (φ : E → ℂ) : Prop :=
  ∃ c : ℝ, ∀ X ∈ u ∩ reg, ‖φ X‖ * rootDiscriminant R X ^ N ≤ c

/-- The functions of `A` are bounded by negative powers of the discriminant of `R` with one
exponent for all of them: there is `N` such that each `φ ∈ A` has a constant `c_φ` with
`|φ(X)| ≤ c_φ D_R(X)^{-N}` on `u ∩ reg`. This is the form of IX.3.2 (4) and of Lemma IX.3.3,
where `N` depends on the operator `U` and `c` on the function `f`. -/
def IsUniformlyDiscriminantBounded {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u reg : Set E) (R : Finset (E →ₗ[ℝ] ℂ)) (A : Set (E → ℂ)) : Prop :=
  ∃ N : ℕ, ∀ φ ∈ A, IsBoundedWithExponent u reg R N φ

/-- The step of IX.3.3: on a bounded set `u`, let `ψ = base − ∑ᵢ aᵢ τᵢ φᵢ` on the regular
points, where `base` is bounded for the roots `R` with exponent `N₀`, each `φᵢ` is bounded
for a subset `Rᵢ ⊆ R` with exponent `Nᵢ`, and each `τᵢ` is bounded on `u`. Then `ψ` is
bounded for `R` with every exponent `N` that is at least `N₀` and every `Nᵢ`. -/
def BoundTransferStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (u reg : Set E), Bornology.IsBounded u →
    ∀ (R : Finset (E →ₗ[ℝ] ℂ)) (n : ℕ) (Rs : Fin n → Finset (E →ₗ[ℝ] ℂ)) (a : Fin n → ℂ)
      (τ φ : Fin n → E → ℂ) (base ψ : E → ℂ) (N₀ N : ℕ) (Ns : Fin n → ℕ),
    N₀ ≤ N → (∀ i, Ns i ≤ N) →
    (∀ i, Rs i ⊆ R) → (∀ i, ∃ T : ℝ, ∀ X ∈ u, ‖τ i X‖ ≤ T) →
    (∀ i, IsBoundedWithExponent u reg (Rs i) (Ns i) (φ i)) →
    IsBoundedWithExponent u reg R N₀ base →
    (∀ X ∈ u ∩ reg, ψ X = base X - ∑ i, a i * τ i X * φ i X) →
    IsBoundedWithExponent u reg R N ψ

/-- The recursion IX.3.3 (1) in the coordinates `X ∈ E`, for a family of groups ordered by a
well-founded relation `smaller` (the groups `G'(s)` with `s ≠ 1`, below `G`). For a group `H`
and an operator `U : Operator H` (an element of `Sym(t)`): `roots H` are the roots of `H_η`,
`stable H U` the functions `X ↦ ∂_U S^{H̃}_{M̃}(exp(X) η, f)` for all test functions `f`, and
`weighted H U` the functions `X ↦ ∂_U Λ^{H̃}_{M̃}(exp(X) η, f)`. For each `U` there are finitely
many smaller groups `H'ᵢ`, whose roots are among those of `H`, operators `U'ᵢ` (the transfers
`Ξ₁(s; U)`), constants `aᵢ` and factors `τᵢ` bounded on `u`, all independent of `f`, such that
every stable function for `U` is a weighted function for `U` minus `∑ᵢ aᵢ τᵢ ψᵢ` with `ψᵢ` a
stable function of `H'ᵢ` for `U'ᵢ`. -/
structure StableRecursion (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u reg : Set E) where
  Group : Type v
  smaller : Group → Group → Prop
  wf : WellFounded smaller
  roots : Group → Finset (E →ₗ[ℝ] ℂ)
  Operator : Group → Type v
  stable : (H : Group) → Operator H → Set (E → ℂ)
  weighted : (H : Group) → Operator H → Set (E → ℂ)
  recursion : ∀ (H : Group) (U : Operator H), ∃ (n : ℕ) (H' : Fin n → Group)
    (U' : (i : Fin n) → Operator (H' i)) (a : Fin n → ℂ) (τ : Fin n → E → ℂ),
    (∀ i, smaller (H' i) H) ∧ (∀ i, roots (H' i) ⊆ roots H) ∧
    (∀ i, ∃ T : ℝ, ∀ X ∈ u, ‖τ i X‖ ≤ T) ∧
    ∀ φ ∈ stable H U, ∃ base ∈ weighted H U, ∃ ψ : Fin n → E → ℂ,
      (∀ i, ψ i ∈ stable (H' i) (U' i)) ∧
      ∀ X ∈ u ∩ reg, φ X = base X - ∑ i, a i * τ i X * ψ i X

/-- Lemma IX.3.3 from the recursion: if for every group and operator the weighted functions
are bounded for the roots of the group with one exponent (IX.3.2 (4) and its extension to
`Λ`), so are the stable functions. -/
def StableBoundStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (u reg : Set E), Bornology.IsBounded u → ∀ S : StableRecursion.{u,v} E u reg,
    (∀ H U, IsUniformlyDiscriminantBounded u reg (S.roots H) (S.weighted H U)) →
    ∀ H U, IsUniformlyDiscriminantBounded u reg (S.roots H) (S.stable H U)

/-- The two statements of the module. -/
def DiscriminantBoundStatement : Prop :=
  BoundTransferStatement.{u} ∧ StableBoundStatement.{u,v}

end Langlands.Stabilization.Local.Archimedean
