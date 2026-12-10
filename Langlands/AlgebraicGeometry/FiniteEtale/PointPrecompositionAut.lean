import Langlands.AlgebraicGeometry.FiniteEtale.PointIsomorphismPath

/-! # Precomposition by an automorphism of a field-valued point -/

noncomputable section

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.AlgebraicGeometry.FiniteEtale

variable {Ω : Type u} [Field Ω] {S : Scheme.{u}}
  {s : Spec (.of Ω) ⟶ S} {hs : ∀ Y : Cover S, Finite (Fiber s Y)}
  {g : Spec (.of Ω) ≅ Spec (.of Ω)}

/-- The loop at a fixed point which precomposes a lift by the field automorphism. -/
def pointPrecompositionAut (hg : g.hom ≫ s = s) : FundamentalGroup s hs :=
  Aut.of (fiberFunctorPointIso (Over.isoMk g hg).symm)

@[simp] theorem pointPrecompositionAut_app_left (hg : g.hom ≫ s = s)
    (Y : Cover S) (x : Fiber s Y) :
    ((pointPrecompositionAut (hs := hs) hg).asIso.hom.app Y x).left =
      g.hom ≫ x.left := rfl

/-- A point-isomorphism loop is determined by the underlying morphism
used to precompose lifts. -/
theorem fiberFunctorPointIso_eq_pointPrecompositionAut (hg : g.hom ≫ s = s)
    (e : Over.mk s ≅ Over.mk s) (he : e.inv.left = g.hom) :
    fiberFunctorPointIso (hs := hs) (ht := hs) e =
      (pointPrecompositionAut (hs := hs) hg).asIso := by
  apply Iso.ext
  ext Y x
  apply Over.OverMorphism.ext
  rw [fiberFunctorPointIso_hom_app, pointPrecompositionAut_app_left]
  change e.inv.left ≫ x.left = g.hom ≫ x.left
  rw [he]

/-- The point isomorphism from the identity to its composite with a field
automorphism. Its inverse is the automorphism on the underlying schemes. -/
def fieldIdentityPrecompositionIso (g : Spec (.of Ω) ≅ Spec (.of Ω)) :
    Over.mk (𝟙 (Spec (.of Ω))) ≅ Over.mk (𝟙 (Spec (.of Ω)) ≫ g.hom) :=
  (Over.isoMk g (by simp)).symm

@[simp] theorem fieldIdentityPrecompositionIso_inv_left
    (g : Spec (.of Ω) ≅ Spec (.of Ω)) :
    (fieldIdentityPrecompositionIso g).inv.left = g.hom := rfl

end Langlands.AlgebraicGeometry.FiniteEtale
