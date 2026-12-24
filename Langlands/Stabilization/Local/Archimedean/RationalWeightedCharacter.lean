import Langlands.Stabilization.Local.Archimedean.RationalNormalization
import Langlands.TraceFormula.Ordinary.OutsideSplitting

/-! # Rational weighted characters, MW IX.5.2

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.5.2, printed
pp. 1065–1066, and the first identity of IX.5.4, printed p. 1068.

Fix `P̃ ∈ 𝓟(M̃)`. For `P̃' ∈ 𝓟(M̃)` put `μ_{P'|P}(π_λ) = r_{P|P'}(π_λ)⁻¹ r_{P'|P}(π_λ)⁻¹` and, for
`Λ ∈ i𝒜*_{M̃}`, `M(π_λ; Λ, P̃') = μ_{P'|P}(π_λ)⁻¹ μ_{P'|P}(π_{λ+Λ/2}) J_{P'|P}(π_λ)⁻¹ J_{P'|P}(π_{λ+Λ})`.
The rational variant `M^rat(π_λ; Λ, P̃')` replaces `r` by `r^rat` and `J` by `R^rat` (IX.5.1). The
weighted characters are `J^G̃_M̃(π̃_λ, f) = trace(M^G̃_M̃(π_λ) Ind^G̃_P̃(π̃_λ, f))` and its rational
variant. IX.5.4 (2) states `M(π_λ; Λ, P̃') = ρ(π_λ : Λ, P̃') M^rat(π_λ; Λ, P̃')` with
`ρ(π_λ : Λ, P̃') = ρ_{P|P'}(π_λ) ρ_{P|P'}(π_{λ+Λ/2})⁻¹ ρ_{P'|P}(π_{λ+Λ/2})⁻¹ ρ_{P'|P}(π_{λ+Λ})`.

The `(G̃, M̃)`-families are those of `Langlands.GMFamily`: a family is a function
`Finset E → StrongDual ℝ a → ℂ` on the positive-root sets of the chambers of `a = 𝒜_{M̃}`, evaluated
at the imaginary parameter `iΛ` for `Λ : StrongDual ℝ a`; its value at `Λ = 0` is
`Langlands.TraceFormula.Ordinary.OutsideSplitting.coefficient`. Operator inverses are Mathlib's
`Ring.inverse`, which is `0` at non-units; scalar inverses give `0` at `0`. -/

noncomputable section

open Filter
open Langlands.GMFamily Langlands.TraceFormula.Ordinary.OutsideSplitting

namespace Langlands.Stabilization.Local.Archimedean

universe u v w

/-- The intertwining data of MW IX.5.2 for a fixed `P̃ ∈ 𝓟(M̃)`, indexed by `P̃' ∈ 𝓟(M̃)` through
its set of positive roots `P' : Finset E`.
* `imag` is the inclusion `Λ ↦ iΛ` of `i𝒜*_{M̃}` into the complex parameter space `V`
  (standing for `𝒜*_{M̃,ℂ}`), with `Λ : StrongDual ℝ a` as in `Langlands.GMFamily`.
* `forward P'` records the roots of `Σ_{P'|P}` entering `r_{P'|P}(π_λ)`, and `backward P'` those of
  `Σ_{P|P'}` entering `r_{P|P'}(π_λ)` (`NormalizationData` of IX.5.1).
* `J P' λ` is `J_{P'|P}(π_λ)`, an element of a complex algebra `A` standing for the operators on
  the space of functions on `K` that realizes all the induced representations. -/
structure IntertwiningFamily {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : Submodule ℝ E) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (A : Type w) [Ring A] [Algebra ℂ A] where
  /-- `Λ ↦ iΛ`, from `i𝒜*_{M̃}` to `𝒜*_{M̃,ℂ}`. -/
  imag : StrongDual ℝ a →ₗ[ℝ] V
  /-- The roots of `Σ_{P'|P}`, with their factors of `r_{P'|P}(π_λ)`. -/
  forward : Finset E → NormalizationData V
  /-- The roots of `Σ_{P|P'}`, with their factors of `r_{P|P'}(π_λ)`. -/
  backward : Finset E → NormalizationData V
  /-- The intertwining operators `J_{P'|P}(π_λ)`. -/
  J : Finset E → V → A

namespace IntertwiningFamily

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a : Submodule ℝ E}
  {V : Type u} [AddCommGroup V] [Module ℂ V] {A : Type w} [Ring A] [Algebra ℂ A]

/-- `μ_{P'|P}(π_λ) = r_{P|P'}(π_λ)⁻¹ r_{P'|P}(π_λ)⁻¹`. -/
def mu (F : IntertwiningFamily a V A) (P' : Finset E) (l : V) : ℂ :=
  ((F.backward P').factor l)⁻¹ * ((F.forward P').factor l)⁻¹

/-- `μ^rat_{P'|P}(π_λ) = r^rat_{P|P'}(π_λ)⁻¹ r^rat_{P'|P}(π_λ)⁻¹`. -/
def muRat (F : IntertwiningFamily a V A) (P' : Finset E) (l : V) : ℂ :=
  ((F.backward P').rationalFactor l)⁻¹ * ((F.forward P').rationalFactor l)⁻¹

/-- The partially normalized operator `R^rat_{P'|P}(π_λ) = ρ_{P'|P}(π_λ)⁻¹ J_{P'|P}(π_λ)`. -/
def ratJ (F : IntertwiningFamily a V A) (P' : Finset E) (l : V) : A :=
  (F.forward P').partialNormalization (F.J P') l

/-- Arthur's operator `M(π_λ; Λ, P̃') = μ_{P'|P}(π_λ)⁻¹ μ_{P'|P}(π_{λ+Λ/2})
J_{P'|P}(π_λ)⁻¹ J_{P'|P}(π_{λ+Λ})`, at the imaginary parameter `iΛ`. -/
def operator (F : IntertwiningFamily a V A) (P' : Finset E) (l : V) (Λ : StrongDual ℝ a) : A :=
  ((F.mu P' l)⁻¹ * F.mu P' (l + (2⁻¹ : ℂ) • F.imag Λ)) •
    (Ring.inverse (F.J P' l) * F.J P' (l + F.imag Λ))

/-- MW's operator `M^rat(π_λ; Λ, P̃') = μ^rat_{P'|P}(π_λ)⁻¹ μ^rat_{P'|P}(π_{λ+Λ/2})
R^rat_{P'|P}(π_λ)⁻¹ R^rat_{P'|P}(π_{λ+Λ})`, at the imaginary parameter `iΛ`. -/
def ratOperator (F : IntertwiningFamily a V A) (P' : Finset E) (l : V) (Λ : StrongDual ℝ a) :
    A :=
  ((F.muRat P' l)⁻¹ * F.muRat P' (l + (2⁻¹ : ℂ) • F.imag Λ)) •
    (Ring.inverse (F.ratJ P' l) * F.ratJ P' (l + F.imag Λ))

/-- MW's scalar `ρ(π_λ : Λ, P̃') = ρ_{P|P'}(π_λ) ρ_{P|P'}(π_{λ+Λ/2})⁻¹ ρ_{P'|P}(π_{λ+Λ/2})⁻¹
ρ_{P'|P}(π_{λ+Λ})` (IX.5.4 (2)), at the imaginary parameter `iΛ`. -/
def rhoFamily (F : IntertwiningFamily a V A) (P' : Finset E) (l : V) (Λ : StrongDual ℝ a) : ℂ :=
  (F.backward P').rho l * ((F.backward P').rho (l + (2⁻¹ : ℂ) • F.imag Λ))⁻¹ *
    ((F.forward P').rho (l + (2⁻¹ : ℂ) • F.imag Λ))⁻¹ * (F.forward P').rho (l + F.imag Λ)

/-- The values of `ρ_{P|P'}` and `ρ_{P'|P}` entering `M^rat(π_λ; Λ, P̃')` and
`ρ(π_λ : Λ, P̃')` are nonzero: `ρ_{P|P'}` at `λ` and `λ + Λ/2`, `ρ_{P'|P}` at `λ`, `λ + Λ/2` and
`λ + Λ`. -/
def RhoNonvanishing (F : IntertwiningFamily a V A) (P' : Finset E) (l : V)
    (Λ : StrongDual ℝ a) : Prop :=
  (F.backward P').rho l ≠ 0 ∧ (F.backward P').rho (l + (2⁻¹ : ℂ) • F.imag Λ) ≠ 0 ∧
    (F.forward P').rho l ≠ 0 ∧ (F.forward P').rho (l + (2⁻¹ : ℂ) • F.imag Λ) ≠ 0 ∧
    (F.forward P').rho (l + F.imag Λ) ≠ 0

/-- The scalar family `P̃' ↦ (Λ ↦ trace(M(π_λ; iΛ, P̃') I))` for a linear functional `tr` (the
trace) and an operator `I` (standing for `Ind^G̃_P̃(π̃_λ, f)`). -/
def traceFamily (F : IntertwiningFamily a V A) (tr : A →ₗ[ℂ] ℂ) (I : A) (l : V) :
    Finset E → StrongDual ℝ a → ℂ :=
  fun P' Λ => tr (F.operator P' l Λ * I)

/-- The scalar family `P̃' ↦ (Λ ↦ trace(M^rat(π_λ; iΛ, P̃') I))`. -/
def ratTraceFamily (F : IntertwiningFamily a V A) (tr : A →ₗ[ℂ] ℂ) (I : A) (l : V) :
    Finset E → StrongDual ℝ a → ℂ :=
  fun P' Λ => tr (F.ratOperator P' l Λ * I)

/-- The weighted character `J^G̃_M̃(π̃_λ, f)`: the value at `Λ = 0` of the `(G̃, M̃)`-family
`traceFamily`, for `I = Ind^G̃_P̃(π̃_λ, f)`. -/
def weightedCharacter [FiniteDimensional ℝ E] (R : Finset E) (F : IntertwiningFamily a V A)
    (tr : A →ₗ[ℂ] ℂ) (I : A) (l : V) : ℂ :=
  coefficient R a (F.traceFamily tr I l)

/-- The rational weighted character `J^{rat,G̃}_M̃(π̃_λ, f)` of MW IX.5.2: the value at `Λ = 0` of
the `(G̃, M̃)`-family `ratTraceFamily`, for `I = Ind^G̃_P̃(π̃_λ, f)`. -/
def rationalWeightedCharacter [FiniteDimensional ℝ E] (R : Finset E)
    (F : IntertwiningFamily a V A) (tr : A →ₗ[ℂ] ℂ) (I : A) (l : V) : ℂ :=
  coefficient R a (F.ratTraceFamily tr I l)

end IntertwiningFamily

open IntertwiningFamily

/-- MW IX.5.2 and IX.5.4 (2):
* `M(π_λ; Λ, P̃') = ρ(π_λ : Λ, P̃') M^rat(π_λ; Λ, P̃')` where the values of `ρ_{P|P'}` and `ρ_{P'|P}`
  involved are nonzero;
* consequently, if these values are nonzero for `Λ` near `0` off the walls, the weighted character
  is the value at `0` of the product of the family `ρ(π_λ : Λ, P̃')` and the rational trace
  family;
* if they are nonzero for all `Λ` and `P̃' ∈ 𝓟(M̃)`, and the trace family of `M` and the family
  `ρ(π_λ : Λ, P̃')` are `(G̃, M̃)`-families, then so is the trace family of `M^rat`. -/
def RationalWeightedCharacterStatement : Prop :=
  (∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a : Submodule ℝ E}
      {V : Type u} [AddCommGroup V] [Module ℂ V] {A : Type w} [Ring A] [Algebra ℂ A]
      (F : IntertwiningFamily a V A) (P' : Finset E) (l : V) (Λ : StrongDual ℝ a),
      F.RhoNonvanishing P' l Λ →
        F.operator P' l Λ = F.rhoFamily P' l Λ • F.ratOperator P' l Λ) ∧
  (∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (R : Finset E) {a : Submodule ℝ E}
      {V : Type u} [AddCommGroup V] [Module ℂ V] {A : Type w} [Ring A] [Algebra ℂ A]
      (F : IntertwiningFamily a V A) (tr : A →ₗ[ℂ] ℂ) (I : A) (l : V),
      (∀ P' ∈ parabolics R a, ∀ᶠ x in approach R a, F.RhoNonvanishing P' l (innerSL ℝ x)) →
        F.weightedCharacter R tr I l =
          coefficient R a (familyMul a (fun P' Λ => F.rhoFamily P' l Λ)
            (F.ratTraceFamily tr I l))) ∧
  (∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (R : Finset E) {a : Submodule ℝ E}
      {V : Type u} [AddCommGroup V] [Module ℂ V] {A : Type w} [Ring A] [Algebra ℂ A]
      (F : IntertwiningFamily a V A) (tr : A →ₗ[ℂ] ℂ) (I : A) (l : V),
      (∀ P' ∈ parabolics R a, ∀ Λ : StrongDual ℝ a, F.RhoNonvanishing P' l Λ) →
      IsFamily R a (F.traceFamily tr I l) →
      IsFamily R a (fun P' Λ => F.rhoFamily P' l Λ) →
        IsFamily R a (F.ratTraceFamily tr I l))

end Langlands.Stabilization.Local.Archimedean
