import Langlands.Endoscopy.Weighted.WeightedForms
import Langlands.LocalField.CharZeroPadicRealization
import Langlands.LocalField.ResidueNormalization
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Normalization of the transferred regular weighted sum -/

noncomputable section
open Langlands.LocalField Langlands.CharZeroLocalField Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w t

/-- Determinant on the moving quotient of a finite order integral action. -/
def MovingDeterminantStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n m : ℕ),
    0 < m → ¬ residueChar F ∣ m → ∀ θ : Matrix (Fin n) (Fin n) ℤ,
    θ ^ m = 1 → (1 - θ).det ≠ 0 →
    residueNormalizedAbsoluteValue F ((1 - θ).det : F) = 1

/-- Comparison of the full and Levi component indices when the centralizer
is abelian and contains the split subgroup cutting out the Levi. -/
def ComponentIndexStatement : Prop :=
  ∀ (A : Tests.{u,v}) (R : Ordinary A) (x : R.X) (M split connected : Subgroup R.G),
    IsMulCommutative (R.space.centralizer x) → split ≤ R.space.centralizer x →
    Subgroup.centralizer (split : Set R.G) ≤ M →
    R.space.centralizer x ≤ M ∧
      connected.relIndex (M ⊓ R.space.centralizer x) = connected.relIndex (R.space.centralizer x)

/-- The coefficients of the regular row in Levi coordinates. Different
representatives can contribute at the same orbital index. -/
def leviRow {A : Tests.{u,v}} (R : Ordinary A) (M : Subgroup R.G) {P : Type w} [Fintype P]
    (δ : P → R.X) (connected : P → Subgroup R.G) (index : P → A.Index)
    (Δ : P → ℂ) (d : ℝ) : A.Index →₀ ℂ :=
  ∑ r, Finsupp.single (index r)
    ((Real.sqrt d : ℂ) * Δ r / ((connected r).relIndex (M ⊓ R.space.centralizer (δ r)) : ℂ))

/-- Evaluation of the transpose of a matching row on the weighted form
in ambient coordinates. The connected subgroup is common to both formulas. -/
def RegularRowStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n m : ℕ),
    0 < m → ¬ residueChar F ∣ m → ∀ θ : Matrix (Fin n) (Fin n) ℤ,
    θ ^ m = 1 → (1 - θ).det ≠ 0 →
    ∀ (A B : Tests.{u,v}) (R : Ordinary A) (h : Matching A B) (T : A.Q →ₗ[ℂ] B.Q),
    h.IsTransfer T → ∀ (j : h.regular) (M split : Subgroup R.G),
    Subgroup.centralizer (split : Set R.G) ≤ M →
    ∀ (P : Type w) [Fintype P] (δ : P → R.X) (connected : P → Subgroup R.G)
      (index : P → A.Index) (Δ J : P → ℂ),
    (∀ r, IsMulCommutative (R.space.centralizer (δ r))) →
    (∀ r, split ≤ R.space.centralizer (δ r)) →
    h.coeff j = leviRow R M δ connected index Δ
      (residueNormalizedAbsoluteValue F ((1 - θ).det : F)) →
    (∀ r, R.r (A.eval (index r)) = J r) →
    R.transferred T (B.eval j.val) =
      ∑ r, Δ r * J r / ((connected r).relIndex (R.space.centralizer (δ r)) : ℂ)

def RegularNormalizationStatement : Prop :=
  MovingDeterminantStatement.{t} ∧ ComponentIndexStatement.{u,v} ∧ RegularRowStatement.{u,v,w,t}

end Langlands.Endoscopy.Weighted.Unramified
