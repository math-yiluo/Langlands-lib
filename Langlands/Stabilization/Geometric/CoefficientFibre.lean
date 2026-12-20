import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Basis.Basic

/-! # The geometric coefficient equations on a semisimple part -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open Module

universe u v w x y

namespace CoefficientFibre

variable {H : Type u} [AddCommGroup H] [Module ℂ H]
    {U : Submodule ℂ (H →ₗ[ℂ] ℂ)} {Γ : Type v} {D : Type w} {P : Type x}

/-- One summand for each pair of a datum other than the distinguished one
and a stable index of its auxiliary group. `t` is transfer back to the tests of `G`. -/
def proper (t : P → U) (ι : P → ℂ) (c : P →₀ ℂ) : U :=
  Finsupp.linearCombination ℂ (fun p => ι p • t p) c

/-- The residual distribution for a quasi-split group. -/
def residual (A : Basis Γ ℂ U) (a : Γ →₀ ℂ) (R : U) : U :=
  A.repr.symm a - R

/-- Coordinates on the entire endoscopic basis, before restriction to stable indices. -/
def stableCoeff (A : Basis Γ ℂ U) (B : Basis D ℂ U) (a : Γ →₀ ℂ) (R : U) : D →₀ ℂ :=
  B.repr (residual A a R)

/-- The endoscopic coefficients. The second term is present only in the quasi-split case. -/
def endoscopicCoeff (A : Basis Γ ℂ U) (B : Basis D ℂ U) (R : U)
    (b : D →₀ ℂ) (qs : Bool) : Γ →₀ ℂ :=
  A.repr (R + if qs then B.repr.symm b else 0)

/-- The sum of the basis values with the given coefficients, on a single test. -/
def expansion (A : Basis Γ ℂ U) (a : Γ →₀ ℂ) (f : H) : ℂ :=
  ∑ γ ∈ a.support, a γ * (A γ).val f

end CoefficientFibre

open CoefficientFibre

/-- The algebraic part of (7.1)–(7.4) and Lemma 7.2, in one subspace of distributions.
The transfer matrices in the two directions are `A.repr (B δ)` and `B.repr (A γ)`.
The map `q` sends a test to its stable image. -/
def CoefficientFibreStatement : Prop :=
  ∀ {H : Type u} [AddCommGroup H] [Module ℂ H]
    {U : Submodule ℂ (H →ₗ[ℂ] ℂ)} {Γ : Type v} {D : Type w} {P : Type x}
    (A : Basis Γ ℂ U) (B : Basis D ℂ U) (a : Γ →₀ ℂ)
    (t : P → U) (ι : P → ℂ) (c : P →₀ ℂ)
    {L : Type y} [AddCommGroup L] [Module ℂ L] (q : H →ₗ[ℂ] L) (s : Set D),
    (∀ d : U, (∀ f, q f = 0 → d.val f = 0) ↔ d ∈ Submodule.span ℂ (B '' s)) →
    let R := proper t ι c
    let b := stableCoeff A B a R
    let E := endoscopicCoeff A B R b
    (∀ γ, A.repr R γ = ∑ p ∈ c.support, ι p * c p * A.repr (t p) γ) ∧
    (∀ δ, b δ = ∑ γ ∈ (a - A.repr R).support,
      (a γ - A.repr R γ) * B.repr (A γ) δ) ∧
    (∀ qs γ, E qs γ = A.repr R γ +
      if qs then ∑ δ ∈ b.support, b δ * A.repr (B δ) γ else 0) ∧
    (∀ b' : D →₀ ℂ, endoscopicCoeff A B R b' true = a ↔ b' = b) ∧
    (∀ f, expansion A (E false) f = ∑ p ∈ c.support, ι p * c p * (t p).val f) ∧
    (∀ f, expansion B b f = expansion A a f - expansion A (E false) f) ∧
    (∀ qs, (∀ f, expansion A (E qs) f = expansion A a f) ↔ E qs = a) ∧
    ((∀ f, q f = 0 → expansion B b f = 0) ↔ ∀ δ, δ ∉ s → b δ = 0)

end Langlands.Stabilization.Geometric
