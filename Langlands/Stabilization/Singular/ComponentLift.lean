import Langlands.Stabilization.Singular.RelativeCentre

/-! # Lifting the identity component of the relative fixed dual -/

noncomputable section

namespace Langlands.Stabilization.Singular

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open Endoscopy.LocalDuality

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))}
  (hI : IsConnectedReductive I) (hG : IsConnectedReductive G) (i : I ⟶ G)
  {Δ : Type} [Group Δ] (d : Δ →* Gal(AlgebraicClosure F/F))

/-- Restrict the fixed condition along a decomposition homomorphism. -/
def localRestriction : fixedDual (relativeAction hI hG i) →*
    fixedDual ((relativeAction hI hG i).comp d) where
  toFun z := ⟨z.val, fun σ => z.property (d σ)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Projection of local fixed points to the fixed quotient. -/
def localProjection : fixedDual ((centreAction hI).comp d) →*
    fixedDual ((relativeAction hI hG i).comp d) where
  toFun y := ⟨project hI hG i y.val, fun σ x => y.property σ x.val⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- A point of the local relative fixed dual lifts exactly when its component lifts. -/
def ComponentLiftStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {I G : GroupScheme (Spec (CommRingCat.of F))}
    (hI : IsConnectedReductive I) (hG : IsConnectedReductive G) (i : I ⟶ G)
    {Δ : Type} [Group Δ] (d : Δ →* Gal(AlgebraicClosure F/F))
    (z : fixedDual ((relativeAction hI hG i).comp d)),
    z ∈ (localProjection hI hG i d).range ↔
      component ((relativeAction hI hG i).comp d) z ∈
        ((component ((relativeAction hI hG i).comp d)).comp (localProjection hI hG i d)).range

end Langlands.Stabilization.Singular
