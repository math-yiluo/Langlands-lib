import Langlands.Stabilization.Descent.NonstandardSplitting
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map

/-! # Weighted products and contraction at the extra places -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Endoscopy.Nonstandard
open scoped TensorProduct

variable {Γ I Ω : Type} [Group Γ] [Finite Γ] [Finite I] [Fintype Ω]
  {D : DualCenterData Γ I Ω} {U : Type} [Fintype U]

/-- The square of fixed dual centres for one choice of local Levi subgroups
in the splitting formula. -/
structure Square (N : D.Clearing) (U : Type) where
  H : U → Type
  J : U → Type
  Ψ : U → Type
  [group : ∀ v, Group (H v)]
  [finiteH : ∀ v, Finite (H v)]
  [finiteJ : ∀ v, Finite (J v)]
  [finiteΨ : ∀ v, Fintype (Ψ v)]
  L : ∀ v, DualCenterData (H v) (J v) (Ψ v)
  P : ∀ v, (L v).Clearing
  q₂ : D.fixedCenter →* (∀ v, (L v).fixedCenter)
  q₁ : D.fixedCenter →* (∀ v, (L v).fixedCenter)
  common : ∀ v, (P v).n = N.n
  onto : Function.Surjective q₂
  finite : Finite q₂.ker
  commutes : ∀ z v, (P v).jHat (q₂ z v) = q₁ (N.jHat z) v
  determinant : ℝ

attribute [instance] Square.group Square.finiteH Square.finiteJ Square.finiteΨ

variable {N : D.Clearing}

def Square.first (S : Square N U) : ℝ := S.determinant / Nat.card S.q₁.ker

def Square.second (S : Square N U) : ℝ := S.determinant / Nat.card S.q₂.ker

variable {M : U → Type} [∀ v, AddCommGroup (M v)] [∀ v, Module ℂ (M v)]
  {R : Type} [Fintype R]

/-- The splitting expansion of a weighted functional, tested on pure tensors. -/
def Splits (s : (⨂[ℂ] v, M v) →ₗ[ℂ] ℂ) (e : R → ℝ) (a : R → ∀ v, M v →ₗ[ℂ] ℂ) : Prop :=
  ∀ x : ∀ v, M v, s (PiTensorProduct.tprod ℂ x) = ∑ r, (e r : ℂ) * ∏ v, a r v (x v)

/-- Contract the factor at the additional places against its weighted
functional and induce the distribution at the retained places. -/
def contract {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z] (s : X →ₗ[ℂ] ℂ) (i : Y →ₗ[ℂ] Z) : X ⊗[ℂ] Y →ₗ[ℂ] Z :=
  TensorProduct.lift (s.smulRight i)

/-- MW VII.9.4 and the contraction of one Levi summand in VII.9.6. -/
def NonstandardProductsStatement : Prop :=
  ∀ {Γ I Ω : Type} [Group Γ] [Finite Γ] [Finite I] [Fintype Ω]
    {D : DualCenterData Γ I Ω} (N : D.Clearing) {U : Type} [Fintype U]
    {M M' : U → Type} [∀ v, AddCommGroup (M v)] [∀ v, Module ℂ (M v)]
    [∀ v, AddCommGroup (M' v)] [∀ v, Module ℂ (M' v)]
    {R R' : Type} [Fintype R] [Fintype R'] (b : R ≃ R') (S : R → Square N U)
    (j : ∀ v, M v →ₗ[ℂ] M' v) (a : R → ∀ v, M v →ₗ[ℂ] ℂ) (a' : R' → ∀ v, M' v →ₗ[ℂ] ℂ)
    (s : (⨂[ℂ] v, M v) →ₗ[ℂ] ℂ) (s' : (⨂[ℂ] v, M' v) →ₗ[ℂ] ℂ),
    Splits s (fun r => (S r).first) a → Splits s' (fun r => (S (b.symm r)).second) a' →
    (∀ r v x, a r v x = (((S r).P v).coefficient : ℂ) * a' (b r) v (j v x)) →
    (∀ x, s x = (N.coefficient : ℂ) * s' (PiTensorProduct.map j x)) ∧
    ∀ {Y Y' Z Z' : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Y'] [Module ℂ Y']
      [AddCommGroup Z] [Module ℂ Z] [AddCommGroup Z'] [Module ℂ Z']
      (k : Y →ₗ[ℂ] Y') (t : Z →ₗ[ℂ] Z') (i : Y →ₗ[ℂ] Z) (i' : Y' →ₗ[ℂ] Z'),
      (∀ y, t (i y) = i' (k y)) →
      ∀ x : (⨂[ℂ] v, M v) ⊗[ℂ] Y,
        t (contract s i x) = contract s' i' ((N.coefficient : ℂ) •
          TensorProduct.map (PiTensorProduct.map j) k x)

end Langlands.Stabilization.Descent.Nonstandard
