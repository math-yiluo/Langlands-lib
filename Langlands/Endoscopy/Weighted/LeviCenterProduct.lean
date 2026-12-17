import Langlands.Endoscopy.Weighted.RealDualTorus

/-! # Components of fixed dual centres under Levi inclusion -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard

/-- Fixed dual centre in standard Levi coordinates. `J` selects the simple
coroot equations. The finite action may include the twist. -/
def standardFixedCenter (H : BasedDatum.{0,0,0}) {Γ : Type} [Group Γ]
    (ρ : Γ →* basedAutomorphisms H.datum H.base) (J : Set H.I) : Subgroup (DualTorus H) where
  carrier := {t | (∀ j ∈ J, t (.ofAdd (H.datum.coroot j)) = 1) ∧
    ∀ γ, dualAction H (ρ γ).val t = t}
  one_mem' := ⟨fun _ _ => rfl, fun _ => map_one _⟩
  mul_mem' h k := ⟨fun j hj => by rw [MonoidHom.mul_apply, h.1 j hj, k.1 j hj, one_mul],
    fun γ => by rw [map_mul, h.2 γ, k.2 γ]⟩
  inv_mem' h := ⟨fun j hj => by rw [MonoidHom.inv_apply, h.1 j hj, inv_one],
    fun γ => by rw [map_inv, h.2 γ]⟩

/-- `R` is the fixed dual centre of a Levi of the group with fixed dual centre `S`.
Use a common torus in coordinates adapted to the Levi before embedding it. -/
def IsLeviCenterPair (D : BasedDatum.{0,0,0}) (R S : Subgroup (DualTorus D)) : Prop :=
  ∃ (H : BasedDatum.{0,0,0}) (π : D.Y →+ H.Y) (_ : Function.Surjective π)
    (Γ : Type) (_ : Group Γ) (_ : Finite Γ) (ρ : Γ →* basedAutomorphisms H.datum H.base)
    (J : Set H.I), J ⊆ H.simple ∧ (∀ γ j, j ∈ J ↔ (ρ γ).val.indexEquiv j ∈ J) ∧
    R = (standardFixedCenter H ρ J).map (dualProjection (D := H) (E := D) π) ∧
    S = (standardFixedCenter H ρ H.simple).map (dualProjection (D := H) (E := D) π)

/-- Every component of the fixed Levi centre meets the fixed ambient centre. -/
def LeviCenterProductStatement (D : BasedDatum.{0,0,0}) : Prop :=
  ∀ R S, IsLeviCenterPair D R S →
    IsTorusKernel D R ∧ IsTorusKernel D S ∧ S ≤ R ∧ R = S ⊔ dualNeutral D R

end Langlands.Endoscopy.Weighted
