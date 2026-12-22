import Langlands.Stabilization.TwistedElliptic.TotalZero
import Mathlib.GroupTheory.Index

/-! # Restriction of invariant characters in the dual cohomology sequence -/

namespace Langlands.Stabilization.Descent

open TwistedElliptic

universe u

namespace Tamagawa

variable {Γ : Type u} [Group Γ] (D : CoeffComplex Γ)

/-- The action of one Galois element on the last cokernel. -/
def quotientAction (σ : Γ) : Monoid.End (D.C ⧸ D.g.range) :=
  QuotientGroup.map _ _ (D.γ σ) (by
    rintro _ ⟨b, rfl⟩
    exact ⟨D.β σ b, D.naturalG σ b⟩)

/-- Invariant classes in the last cokernel, including any torsion. -/
def fixedQuotient : Subgroup (D.C ⧸ D.g.range) where
  carrier := {q | ∀ σ, quotientAction D σ q = q}
  one_mem' := fun _ => map_one _
  mul_mem' := fun hx hy σ => (map_mul _ _ _).trans (congrArg₂ (· * ·) (hx σ) (hy σ))
  inv_mem' := fun hx σ => (map_inv _ _).trans (congrArg Inv.inv (hx σ))

variable {D} {R : CoeffComplex Γ} (φ : D.Map R)

/-- Invariant characters in the kernel of the last vertical map. -/
def fixedKernel : Subgroup D.C where
  carrier := {z | φ.c z = 1 ∧ ∀ σ, D.γ σ z = z}
  one_mem' := ⟨map_one _, fun _ => map_one _⟩
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨by rw [map_mul, hx, hy, one_mul], fun σ => by rw [map_mul, hx', hy']⟩
  inv_mem' := by
    rintro x ⟨hx, hx'⟩
    exact ⟨by rw [map_inv, hx, inv_one], fun σ => by rw [map_inv, hx']⟩

/-- The restriction homomorphism to invariant characters of the fixed torus
or diagonalizable group. -/
def restrictFixed : fixedKernel φ →* fixedQuotient D :=
  ((QuotientGroup.mk' D.g.range).comp (fixedKernel φ).subtype).codRestrict _ (by
    intro z σ
    exact congrArg (QuotientGroup.mk' D.g.range) (z.property.2 σ))

end Tamagawa

open Tamagawa

/-- The kernel of the dual map of VII.7.14(2) and the resulting cokernel count. -/
def TamagawaRestrictionStatement : Prop :=
  ∀ (Γ : Type u) [Group Γ] [TopologicalSpace Γ]
    (D R : CoeffComplex Γ) [Subsingleton D.A] [Subsingleton R.A] (φ : D.Map R),
    D.DiscreteAction → Function.Injective D.g → Function.Bijective φ.b →
    ∃ e : D.H0 ≃* fixedQuotient D,
      (∀ z : D.cycles, (e (D.classOf z)).val = QuotientGroup.mk' D.g.range z.val.2.2) ∧
      φ.onH0.ker.map e.toMonoidHom = (restrictFixed φ).range ∧
      φ.onH0.range.index * (restrictFixed φ).range.index = Nat.card R.H0

end Langlands.Stabilization.Descent
