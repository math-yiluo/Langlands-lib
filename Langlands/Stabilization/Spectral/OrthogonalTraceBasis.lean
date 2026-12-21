import Langlands.Stabilization.Spectral.TraceBasis
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.GroupTheory.GroupAction.Defs

/-! # Orthogonal bases in the elliptic character space -/

noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace
open Module MulAction

namespace Langlands.Stabilization.Spectral.TraceBasis

universe x t i j e c g

variable {X : Type x} {T : Type t} {I : Type i} {J : Type j}
  {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The effective character on the ambient tests, evaluated after induction. -/
def tests (L : X → E →ₗ[ℂ] ℂ) (P : Basis I ℂ E) (i : I) (f : X) : ℂ := L f (P i)

/-- Finite change from the first algebraic basis to the second. -/
def coordinates (P : Basis I ℂ E) (Q : Basis J ℂ E) : (I →₀ ℂ) ≃ₗ[ℂ] (J →₀ ℂ) :=
  P.repr.symm.trans Q.repr

/-- Orthogonal changes preserve finiteness at fixed central character and
type. For a choice compatible with twists, orbit blocks also satisfy the
hypotheses for changing coordinates of infinite locally finite sums. -/
def OrthogonalStatement : Prop :=
  ∀ {X : Type x} {T : Type t} {I : Type i} {J : Type j}
    {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : T → X → Prop) (L : X → E →ₗ[ℂ] ℂ) (P : Basis I ℂ E) (Q : Basis J ℂ E),
    Pairwise (fun i k => ⟪P i, P k⟫_ℂ = 0) → Pairwise (fun j l => ⟪Q j, Q l⟫_ℂ = 0) →
    Represents (tests L P) (tests L Q) (coordinates P Q) ∧
    (∀ {C : Type c} (p : I → C) (q : J → C), (∀ i j, ⟪P i, Q j⟫_ℂ ≠ 0 → p i = q j) →
      ∀ t μ, {i | i ∈ visible U (tests L P) t ∧ p i = μ}.Finite ↔
        {j | j ∈ visible U (tests L Q) t ∧ q j = μ}.Finite) ∧
    ∀ (Γ : Type g) [Group Γ] [MulAction Γ I] [MulAction Γ J],
      (∀ γ : Γ, ∀ (i : I) (j : J), ⟪P (γ • i), Q (γ • j)⟫_ℂ = 0 ↔ ⟪P i, Q j⟫_ℂ = 0) →
      (∀ i : I, ∃ t, ∀ γ : Γ, γ • i ∈ visible U (tests L P) t) →
      (∀ j : J, ∃ t, ∀ γ : Γ, γ • j ∈ visible U (tests L Q) t) →
      (∀ t, (orbit Γ '' visible U (tests L P) t).Finite) →
      Blocks U (tests L P) (orbit Γ) ∧ Blocks U (tests L Q) (orbit Γ) ∧
      FiniteSources (orbit Γ) (orbit Γ) (coordinates P Q) ∧
      FiniteSources (orbit Γ) (orbit Γ) (coordinates P Q).symm

end Langlands.Stabilization.Spectral.TraceBasis
