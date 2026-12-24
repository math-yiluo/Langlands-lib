import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.LocallyConstant.Basic

/-! # Applying a central sign character to a lifted adjoint cocycle -/

namespace Langlands.Stabilization.Singular

set_option autoImplicit false

variable {Γ H : Type} [Group Γ] [TopologicalSpace Γ] [Group H]

/-- An adjoint cocycle lifted to a cochain in the covering group. -/
structure AdjointLift (a : Γ →* MulAut H) where
  u : Γ → H
  lc : IsLocallyConstant u
  central : ∀ σ τ, u σ * a σ (u τ) * (u (σ * τ))⁻¹ ∈ Subgroup.center H

namespace AdjointLift

variable {a : Γ →* MulAut H} (c : AdjointLift a)

def defect (σ τ : Γ) : Subgroup.center H :=
  ⟨_, c.central σ τ⟩

def signs (χ : Subgroup.center H →* ℤˣ) (σ τ : Γ) : ℤˣ := χ (c.defect σ τ)

end AdjointLift

/-- A locally constant cocycle in degree two with trivial action on the signs. -/
def IsSignCocycle (z : Γ → Γ → ℤˣ) : Prop :=
  IsLocallyConstant (fun p : Γ × Γ => z p.1 p.2) ∧
    ∀ σ τ ν, z σ τ * z (σ * τ) ν = z τ ν * z σ (τ * ν)

/-- The boundary calculation for Kottwitz's sign and the effect of a change of lift
combined with restriction of the acting group and extension of coefficients. -/
def SignDefectStatement : Prop :=
  ∀ {Γ H : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Group H]
    (a : Γ →* MulAut H), (∀ h, IsLocallyConstant fun σ => a σ h) →
    ∀ (c : AdjointLift a) (χ : Subgroup.center H →* ℤˣ),
    (∀ σ (x y : Subgroup.center H), a σ x.val = y.val → χ x = χ y) →
    IsSignCocycle (c.signs χ) ∧ (χ = 1 → c.signs χ = 1) ∧
    ∀ {Δ L : Type} [Group Δ] [TopologicalSpace Δ] [Group L]
      (b : Δ →* MulAut L) (c' : AdjointLift b) (χ' : Subgroup.center L →* ℤˣ),
    (∀ σ (x y : Subgroup.center L), b σ x.val = y.val → χ' x = χ' y) →
    ∀ (φ : Δ →ₜ* Γ) (ψ : H →* L),
    (∀ σ h, b σ (ψ h) = ψ (a (φ σ) h)) →
    (∀ (x : Subgroup.center H) (y : Subgroup.center L), ψ x.val = y.val → χ x = χ' y) →
    ∀ (d : L) (t : Δ → Subgroup.center L), IsLocallyConstant t →
    (∀ σ, c'.u σ = (t σ).val * (d⁻¹ * ψ (c.u (φ σ)) * b σ d)) →
    IsLocallyConstant (fun σ => χ' (t σ)) ∧ ∀ σ τ,
      c'.signs χ' σ τ = c.signs χ (φ σ) (φ τ) * (χ' (t σ) * χ' (t τ) * (χ' (t (σ * τ)))⁻¹)

end Langlands.Stabilization.Singular
