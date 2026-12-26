import Langlands.Endoscopy.SimultaneousTransfer.TransferDescent

/-! # The auxiliary compact subgroups and transfer maps of MW VII.7.4 -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open Endoscopy.SimultaneousTransfer

universe u v w

/-- A place of `V'` outside `V`. `m` takes a tuple of auxiliary elements
to its local component in the ambient group, and `π` maps from the cover. -/
structure AuxiliaryPlace (X : Type u) [Group X] where
  G : Type u
  S : Type u
  [groupG : Group G]
  [groupS : Group S]
  π : S →* G
  m : X →* G
  h : G
  K : Subgroup G
  ad : X → S ≃* S
  lift : ∀ a x, π (ad a x) = m a * π x * (m a)⁻¹
  χ : X →* ℂˣ
  x : S
  Δ : Subgroup S → S → ℂ

attribute [instance] AuxiliaryPlace.groupG AuxiliaryPlace.groupS

namespace AuxiliaryPlace

variable {X : Type u} [Group X] (P : AuxiliaryPlace X)

/-- Preimage of the conjugate of the original compact by `m a * h`.
The cover maps into the centralizer, so intersection is implicit. -/
def level (a : X) : Subgroup P.S :=
  P.K.comap ((MulAut.conj (P.m a * P.h)⁻¹).toMonoidHom.comp P.π)

def value (a : X) : ℂ := P.Δ (P.level a) P.x

/-- Transport of structure and covariance at one matching pair with
nonzero original value. -/
def Laws : Prop :=
  P.value 1 ≠ 0 ∧
  (∀ a, P.Δ ((P.level 1).map (P.ad a).toMonoidHom) (P.ad a P.x) = P.value 1) ∧
  ∀ a, P.Δ (P.level a) (P.ad a P.x) = (↑(P.χ a)⁻¹ : ℂ) * P.value a

end AuxiliaryPlace

/-- The auxiliary compact change in VII.7.1 and the first factor comparison
on p. 877 of VII.7.4. The complete factor, including the finite auxiliary
product, is unchanged by the choice of levels. -/
def DescentLevelsStatement : Prop :=
  ∀ {X : Type u} [Group X] {W : Type u} [Fintype W]
    (P : W → AuxiliaryPlace X) (χ : X →* ℂˣ),
    (∀ w, (P w).Laws) → (∀ a, χ a = ∏ w, (P w).χ a) →
    (∀ w a, ((P w).level 1).map ((P w).ad a).toMonoidHom = (P w).level a ∧
      (P w).value a ≠ 0 ∧ (P w).value 1 / (P w).value a = (↑((P w).χ a)⁻¹ : ℂ)) ∧
    (∀ a, (∏ w, (P w).value 1) / (∏ w, (P w).value a) = (↑(χ a)⁻¹ : ℂ)) ∧
    ∀ {U : Type u} (s : U → X) {A B : Tests.{v,w}} (M : Matching A B)
      (N : U → Matching A B) (reg : ∀ t, ∀ j : M.regular, j.val ∈ (N t).regular),
      (∀ t j, (∏ w, (P w).value (s t)) • (N t).coeff ⟨j.val, reg t j⟩ =
        (∏ w, (P w).value 1) • M.coeff j) →
      (∀ t j, (N t).coeff ⟨j.val, reg t j⟩ = (↑(χ (s t))⁻¹ : ℂ) • M.coeff j) ∧
      ∀ (T : A.Q →ₗ[ℂ] B.Q) (T' : U → A.Q →ₗ[ℂ] B.Q), M.Determines →
        M.IsTransfer T → (∀ t, (N t).IsTransfer (T' t)) →
        ∀ t, T' t = (↑(χ (s t))⁻¹ : ℂ) • T

end Langlands.Stabilization.Descent
