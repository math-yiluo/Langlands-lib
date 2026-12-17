import Langlands.Endoscopy.Weighted.RegularParameter
import Langlands.Endoscopy.Weighted.TameCentralizers

/-! # Inertia orbits of regular parameters -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard LocalGalois.Separable

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {k : Type v} [Field k] [Finite k] {C : FieldFrame k F}
  {D : BasedDatum}

/-- Inclusion of tame values induces a map of Levi quotients. -/
def TameFrame.geometricOrbit (E : TameFrame C) {S : Set D.I}
    (o : ToralOrbit D S E.tameField) : ToralOrbit D S (SeparableClosure F) :=
  Quotient.lift (fun X => toralOrbit S (E.geometricPoint X)) (by
    rintro X Y ⟨w, hw, rfl⟩
    exact toralOrbit_eq_iff.mpr ⟨w, hw, rfl⟩) o

/-- The inertia orbit of each character value has order dividing the Weyl order.
The field criterion for tameness therefore suffices for descent of every representative. -/
def TameRepresentativeStatement {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {k : Type v} [Field k] [Finite k] {C : FieldFrame k F}
    (E : TameFrame C) {Γ : Type*} [Group Γ] [Finite Γ] (π : UnramifiedQuotient F Γ)
    {D : BasedDatum} (ρ : Γ →* D.datum.Aut) (S : Set D.I) : Prop :=
  Function.Injective (E.geometricOrbit (S := S)) ∧
  (IsUnit (Nat.card D.datum.weylGroup : SeparableClosure F) →
    ∀ b : RegularParameter π ρ S,
    (∀ X, toralOrbit S X = b.val → ToralRegular X →
      ∃! r : separableInertia F →* leviWeyl D S,
        ∀ g x, X ((r g).val x) = g.val (X x)) ∧
    (∀ X, toralOrbit S X = b.val → ∀ x,
      Nat.card (MulAction.orbit (separableInertia F) (X x)) ∣ Nat.card D.datum.weylGroup) ∧
    (¬ringChar k ∣ Nat.card D.datum.weylGroup →
      (∀ z : SeparableClosure F, ¬ringChar k ∣ Nat.card (MulAction.orbit (separableInertia F) z) →
        z ∈ E.tameField) →
      (∀ X, toralOrbit S X = b.val → ∃! Y, E.geometricPoint Y = X) ∧
      ∃! o : ToralOrbit D S E.tameField, E.geometricOrbit o = b.val ∧ o.Regular))

end Langlands.Endoscopy.Weighted
