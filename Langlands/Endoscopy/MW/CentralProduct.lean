import Langlands.Endoscopy.TwistedSpace

/-! # Extension of a twisted centre to a space under the endoscopic group -/

noncomputable section
namespace Langlands.Endoscopy.MW
universe u

namespace CentralProduct
variable {Z E H Γ : Type u} [Group Z] [Group H] [Group Γ]
  (B : TwistedSpace Z E) (ξ : Z →* Subgroup.center H)

/-- Move a central factor in the group coordinate to the origin coordinate. -/
def Balance (p q : H × E) : Prop :=
  ∃ z : Z, p.1 = q.1 * (ξ z).val ∧ q.2 = B.left z p.2

abbrev Space := Quot (Balance B ξ)

def pair (g : H) (e : E) : Space B ξ := Quot.mk _ (g, e)

/-- Left and right multiplication descend to the contracted product. -/
def Multiplies (T : TwistedSpace H (Space B ξ)) : Prop :=
  ∀ (x g : H) (e : E), T.left x (pair B ξ g e) = pair B ξ (x * g) e ∧
    T.right (pair B ξ g e) x = pair B ξ (g * x) e

variable (ρ : Γ →* MulAut H) (A : Γ →* Equiv.Perm E)

/-- For each central translation there is a common transform on both sides.
This can be verified on representatives of a group of coinvariants. -/
def Compatible : Prop :=
  ∀ σ : Γ, ∀ z : Z, ∃ w : Z, ρ σ (ξ z).val = (ξ w).val ∧
    ∀ e : E, A σ (B.left z e) = B.left w (A σ e)

/-- The diagonal action on representatives. -/
def Acts (D : Γ →* Equiv.Perm (Space B ξ)) : Prop :=
  ∀ (σ : Γ) (g : H) (e : E), D σ (pair B ξ g e) = pair B ξ (ρ σ g) (A σ e)

end CentralProduct
open CentralProduct

/-- The geometric contracted product of I.1.7, its inner twist and descent
on points, including the fixed-point condition in every origin chart. -/
def CentralProductStatement : Prop :=
  ∀ {Z E H Γ : Type u} [Group Z] [Group H] [Group Γ]
    (B : TwistedSpace Z E) (ξ : Z →* Subgroup.center H),
    (∀ g e h f, pair B ξ g e = pair B ξ h f ↔ Balance B ξ (g, e) (h, f)) ∧
    (∀ e, Function.Bijective (fun g => pair B ξ g e)) ∧
    ∃ T : TwistedSpace H (Space B ξ), Multiplies B ξ T ∧
      (∀ g e, T.ad (pair B ξ g e) = MulAut.conj g) ∧
      ∀ (ρ : Γ →* MulAut H) (A : Γ →* Equiv.Perm E), Compatible B ξ ρ A →
        ∃ D : Γ →* Equiv.Perm (Space B ξ), Acts B ξ ρ A D ∧
          (∀ σ x p, D σ (T.left x p) = T.left (ρ σ x) (D σ p) ∧
            D σ (T.right p x) = T.right (D σ p) (ρ σ x)) ∧
          ∀ g e, (∀ σ, D σ (pair B ξ g e) = pair B ξ g e) ↔
            ∀ σ, ρ σ g * (ξ ((B.chart e).symm (A σ e))).val = g

end Langlands.Endoscopy.MW
