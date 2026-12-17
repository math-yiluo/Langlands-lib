import Mathlib.RepresentationTheory.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.LocallyConstant.Basic

/-! # Arithmetic actions on the two Picard component groups -/

namespace Langlands.Ngo.Local

open Multiplicative

universe u v w r t

/-- Extend the cocharacter formulas for a Frobenius lift to locally constant
actions of the quotient by inertia on both component groups. Test fixed
characters by invariance on the original cocharacter group. -/
def PicardComponentActionStatement : Prop :=
  ∀ {Γ : Type u} [Group Γ] [TopologicalSpace Γ] (I : Subgroup Γ) [I.Normal] (F : Γ),
    Dense {γ : Γ | ∃ (n : ℕ) (i : I), γ = F ^ n * i.val} →
    ∀ {M : Type v} [AddCommGroup M] (ρ : Representation ℤ Γ M),
    (∀ m, IsLocallyConstant (fun γ => ρ γ m)) →
    ∀ {X : Type w} {Y : Type r} [CommGroup X] [CommGroup Y]
      (d : Multiplicative M →* X) (g : X →* Y),
    Function.Surjective d → Function.Surjective g →
    (∀ (i : I) m, d (ofAdd (ρ i.val m)) = d (ofAdd m)) →
    ∀ (U : MulAut X) (V : MulAut Y),
    (∀ m, U (d (ofAdd m)) = d (ofAdd (ρ F m))) → (∀ x, V (g x) = g (U x)) →
    let q := QuotientGroup.mk' I
    ∃! a : ((Γ ⧸ I) →* MulAut X) × ((Γ ⧸ I) →* MulAut Y),
      (∀ γ m, a.1 (q γ) (d (ofAdd m)) = d (ofAdd (ρ γ m))) ∧
      (∀ γ m, a.2 (q γ) (g (d (ofAdd m))) = g (d (ofAdd (ρ γ m)))) ∧
      (∀ x, IsLocallyConstant (fun σ => a.1 σ x)) ∧
      (∀ y, IsLocallyConstant (fun σ => a.2 σ y)) ∧
      a.1 (q F) = U ∧ a.2 (q F) = V ∧
      (∀ σ x, a.2 σ (g x) = g (a.1 σ x)) ∧
      ∀ {T : Type t} [CommGroup T],
        (∀ χ : X →* T, (∀ x, χ (U x) = χ x) ↔
          ∀ γ m, χ (d (ofAdd (ρ γ m))) = χ (d (ofAdd m))) ∧
        (∀ χ : Y →* T, (∀ y, χ (V y) = χ y) ↔
          ∀ γ m, χ (g (d (ofAdd (ρ γ m)))) = χ (g (d (ofAdd m))))

end Langlands.Ngo.Local
