import Langlands.Stabilization.Descent.DescentSelection

/-! # The simply connected cocycle of the reverse inclusion -/

namespace Langlands.Stabilization.Descent

open Endoscopy.TwistedConjugacy Endoscopy.StableOrbit DescentInclusion

universe u v

/-- A local component of the geometric adelic group with an action of a
decomposition group. -/
structure DescentComponent (Γ A : Type u) [Group Γ] [TopologicalSpace Γ]
    [Group A] [MulDistribMulAction Γ A] where
  Δ : Type u
  [grp : Group Δ]
  [top : TopologicalSpace Δ]
  ρ : Δ →* Γ
  cont : Continuous ρ
  H : Type u
  [grpH : Group H]
  [act : MulDistribMulAction Δ H]
  ev : A →* H
  equiv : ∀ σ a, ev (ρ σ • a) = σ • ev a

attribute [instance] DescentComponent.grp DescentComponent.top DescentComponent.grpH
  DescentComponent.act

namespace DescentComponent

variable {Γ S A : Type u} [Group Γ] [TopologicalSpace Γ]
  [Group S] [Group A] [MulDistribMulAction Γ S] [MulDistribMulAction Γ A]
  (P : DescentComponent Γ A)

/-- The class of a global cocycle at a place. -/
def localClass (ι : S →* A) (hi : ∀ (σ : Γ) x, ι (σ • x) = σ • ι x)
    (c : LocallyConstantH1 Γ S) : H1 P.Δ P.H :=
  (restrictClass P.ρ P.cont (P.ev.comp ι)
    (by intro σ x; simp only [MonoidHom.comp_apply, hi, P.equiv]) c).val

/-- A central cocycle at the place, with a chosen trivialization. -/
def Trivializes (c : Cocycle Γ A) (k : P.H) : Prop :=
  ∀ σ, P.ev (c.val (P.ρ σ)) = boundary P.Δ k σ ∧
    boundary P.Δ k σ ∈ Subgroup.center P.H

end DescentComponent

/-- The calculation and application of the simply connected local-global
principle in VII.7.7(9)–(11). -/
def DescentHasseStatement : Prop :=
  ∀ (Γ S A : Type u) [Group Γ] [TopologicalSpace Γ] [Group S] [Group A]
    [MulDistribMulAction Γ S] [MulDistribMulAction Γ A]
    (ι : S →* A) (hi : ∀ (σ : Γ) x, ι (σ • x) = σ • ι x)
    (V : Type v) (P : V → DescentComponent Γ A)
    (m x : A) (β : Γ → A) (κ γ : Cocycle Γ A)
    (α δ : LocallyConstant Γ S) (k g : ∀ v, (P v).H),
    Function.Injective ι →
    (∀ c : LocallyConstantH1 Γ S, (∀ v, (P v).localClass ι hi c =
      neutral (P v).Δ (P v).H) → c.val = neutral Γ S) →
    (∀ σ, ι (δ σ) = boundary Γ x σ * β σ * κ.val σ * γ.val σ) →
    (∀ σ, ι (α σ) = m * (β σ)⁻¹ * (σ • m)⁻¹) →
    (∀ σ, Commute (δ σ) (α σ) ∧ Commute (ι (δ σ)) m) →
    (∀ σ, κ.val σ ∈ Subgroup.center A ∧ γ.val σ ∈ Subgroup.center A) →
    (∀ v, (P v).Trivializes κ (k v) ∧ (P v).Trivializes γ (g v)) →
    ∃ c : Cocycle Γ S, IsLocallyConstant c.val ∧
      (∀ σ, c.val σ = α σ * δ σ ∧
        ι (c.val σ) = m * boundary Γ x σ * κ.val σ * γ.val σ * (σ • m)⁻¹) ∧
      (∀ v σ, (P v).ev (ι (c.val ((P v).ρ σ))) =
        boundary (P v).Δ ((P v).ev (m*x) * k v * g v) σ) ∧
      ∃ Y : S, (∀ σ, c.val σ = boundary Γ Y σ) ∧
        ∀ v, ∃ h : fixedGroup (P v).Δ (P v).H,
          (P v).ev (ι Y) = (P v).ev (m*x) * k v * g v * h.val

end Langlands.Stabilization.Descent
