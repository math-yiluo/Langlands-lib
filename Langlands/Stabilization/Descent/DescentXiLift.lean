import Langlands.Stabilization.Descent.DescentComponents

/-! # Central translations of a stable class in an auxiliary extension -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Endoscopy.TwistedConjugacy

/-- The preimage `U` of the full centralizer acts on the fibre `X` by
conjugation. Its stabilizer at the chosen lift is the full centralizer
upstairs. The two component projections have the same connected kernel. -/
structure DescentXiLift (Γ U Q Q₁ C X : Type) [Group Γ] [Group U] [Group Q] [Group Q₁]
    [CommGroup C] [MulDistribMulAction Γ U] [MulDistribMulAction Γ C]
    [MulDistribMulAction Γ Q] [MulDistribMulAction Γ Q₁]
    [MulAction Γ X] [MulAction U X] [MulAction C X] where
  e : X
  rational : ∀ σ : Γ, σ • e = e
  translate : ∀ x : U, ∃! c : C, x • e = c • e
  conjugate : ∀ (σ : Γ) (x : U) (a : X), σ • (x • a) = (σ • x) • (σ • a)
  central : ∀ (σ : Γ) (c : C) (a : X), σ • (c • a) = (σ • c) • (σ • a)
  π : U →* Q
  onto : Function.Surjective π
  equivariant : ∀ (σ : Γ) (x : U), π (σ • x) = σ • π x
  connected : π.ker ≤ MulAction.stabilizer U e
  π₁ : MulAction.stabilizer U e →* Q₁
  onto₁ : Function.Surjective π₁
  kernel : π₁.ker = π.ker.comap (MulAction.stabilizer U e).subtype
  equivariant₁ : ∀ (σ : Γ) (x y : MulAction.stabilizer U e),
    y.val = σ • x.val → π₁ y = σ • π₁ x

namespace DescentXiLift

variable {Γ U Q Q₁ C X : Type} [Group Γ] [Group U] [Group Q] [Group Q₁]
  [CommGroup C] [MulDistribMulAction Γ U] [MulDistribMulAction Γ C]
  [MulDistribMulAction Γ Q] [MulDistribMulAction Γ Q₁]
  [MulAction Γ X] [MulAction U X] [MulAction C X]

/-- Rational central translations preserving the stable class of the lift.
The conjugator need only have its cocycle in the connected centralizer. -/
def stableFix (D : DescentXiLift Γ U Q Q₁ C X) : Set C :=
  {c | c ∈ fixedGroup Γ C ∧ ∃ x : U, x • D.e = c • D.e ∧
    ∀ σ : Γ, x⁻¹ * (σ • x) ∈ D.π.ker}

end DescentXiLift

/-- MW VII.5.8(3), including geometric exactness and the image on fixed
components. -/
def DescentXiLiftStatement : Prop :=
  ∀ {Γ U Q Q₁ C X : Type} [Group Γ] [Group U] [Group Q] [Group Q₁] [CommGroup C]
    [MulDistribMulAction Γ U] [MulDistribMulAction Γ C]
    [MulDistribMulAction Γ Q] [MulDistribMulAction Γ Q₁]
    [MulAction Γ X] [MulAction U X] [MulAction C X] [SMulCommClass U C X]
    [Finite Q] (D : DescentXiLift Γ U Q Q₁ C X),
    (∃ (i : Q₁ →* Q) (d : Q →* C),
      Function.Injective i ∧ (∀ x, i (D.π₁ x) = D.π x.val) ∧
      (∀ x, x • D.e = d (D.π x) • D.e) ∧
      (∀ (σ : Γ) x, i (σ • x) = σ • i x) ∧ (∀ (σ : Γ) q, d (σ • q) = σ • d q) ∧
      i.range = d.ker ∧ (fixedGroup Γ Q₁).map i = fixedGroup Γ Q ⊓ d.ker ∧
      ((fixedGroup Γ Q).map d : Set C) = D.stableFix) ∧
    D.stableFix.Finite ∧
    Nat.card D.stableFix * Nat.card (fixedGroup Γ Q₁) = Nat.card (fixedGroup Γ Q)

end Langlands.Stabilization.Descent
