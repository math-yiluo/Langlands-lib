import Langlands.Endoscopy.Classical.EvenOrthogonalComponentProof
import Langlands.Endoscopy.Real.OuterCoset
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! # The centralizer of a parameter in the full even orthogonal group -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal

universe u v

section
variable {F : Type u} [Field F] [CharZero F] {m : ℕ} {d : Fˣ}
  {Γ : Type v} [Group Γ] (ρ : Γ →* full m d)

/-- Centralizer of the orthogonal parameter image in the full group. -/
abbrev fullParameterCentralizer := Subgroup.centralizer (Set.range ρ)

/-- Centralizer of the same image in the special group. -/
abbrev specialParameterCentralizer := (fullParameterCentralizer ρ).comap (special m d).subtype

/-- The component of a centralizer element in the split extension by the reflection. -/
def parameterComponent : fullParameterCentralizer ρ →* ℤˣ :=
  SemidirectProduct.rightHom.comp
    ((MulEquiv.ofBijective (assemble m d) (assemble_bijective m d)).symm.toMonoidHom.comp
      (fullParameterCentralizer ρ).subtype)

/-- Reflection of the parameter is conjugate to the original by a special isometry. -/
def HasStableOrthogonalClass : Prop :=
  ∃ h : special m d, ∀ x, h.val * (epsilon m d * ρ x * (epsilon m d)⁻¹) * h.val⁻¹ = ρ x
end

/-- Exactness and outer stability for the two centralizers. Finiteness on the
special side gives the abelian extension problem on the full side. -/
def EvenParameterCentralizerStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {m : ℕ} {d : Fˣ}
    {Γ : Type v} [Group Γ] (ρ : Γ →* full m d),
    (∀ g : fullParameterCentralizer ρ,
      (det m d g.val).val = ((parameterComponent ρ g : ℤ) : F)) ∧
    (∃ e : specialParameterCentralizer ρ ≃* (parameterComponent ρ).ker,
      ∀ g, (e g).val.val = g.val.val) ∧
    (Function.Surjective (parameterComponent ρ) ↔ HasStableOrthogonalClass ρ) ∧
    (Finite (specialParameterCentralizer ρ) →
      Finite (fullParameterCentralizer ρ) ∧ IsMulCommutative (fullParameterCentralizer ρ) ∧
      (∀ g : fullParameterCentralizer ρ, g ^ 2 = 1) ∧
      (HasStableOrthogonalClass ρ → ∀ η : (parameterComponent ρ).ker →* ℂˣ,
        Nonempty (ComponentExtension (parameterComponent ρ) η) ∧
        ∀ τ σ : ComponentExtension (parameterComponent ρ) η,
          ∃! χ : ℤˣ →* ℂˣ, τ.twist χ = σ))

end Langlands.Endoscopy.Real
