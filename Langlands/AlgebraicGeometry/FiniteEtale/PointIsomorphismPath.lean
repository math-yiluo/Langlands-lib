import Langlands.AlgebraicGeometry.FiniteEtale.PathPushforward

/-! # Finite étale paths induced by point isomorphisms -/

noncomputable section

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.AlgebraicGeometry.FiniteEtale

variable {S : Scheme.{u}} {Ω Ω' : Type u} [Field Ω] [Field Ω']
  {s : Spec (.of Ω) ⟶ S} {t : Spec (.of Ω') ⟶ S}
  {hs : ∀ Y : Cover S, Finite (Fiber s Y)}
  {ht : ∀ Y : Cover S, Finite (Fiber t Y)}

/-- An isomorphism of points induces a path by precomposition with its inverse. -/
def fiberFunctorPointIso (e : Over.mk s ≅ Over.mk t) :
    fiberFunctor s hs ≅ fiberFunctor t ht :=
  NatIso.ofComponents (fun Y => FintypeCat.equivEquivIso
    (show Fiber s Y ≃ Fiber t Y from
      { toFun := fun x => e.inv ≫ x
        invFun := fun x => e.hom ≫ x
        left_inv := fun x => by simp
        right_inv := fun x => by simp })) (by
    intro Y Z f
    ext x
    change e.inv ≫ (x ≫ f.hom) = (e.inv ≫ x) ≫ f.hom
    rw [Category.assoc])

@[simp] theorem fiberFunctorPointIso_hom_app (e : Over.mk s ≅ Over.mk t)
    (Y : Cover S) (x : Fiber s Y) :
    (fiberFunctorPointIso (hs := hs) (ht := ht) e).hom.app Y x = e.inv ≫ x := rfl

/-- A pushed point-isomorphism path is the path for the same isomorphism over
the new base. -/
theorem pathPushforward_fiberFunctorPointIso {B : Scheme.{u}} (b : S ⟶ B)
    (hsb : ∀ Y : Cover B, Finite (Fiber (s ≫ b) Y))
    (htb : ∀ Y : Cover B, Finite (Fiber (t ≫ b) Y)) (e : Over.mk s ≅ Over.mk t) :
    pathPushforward b hsb htb (fiberFunctorPointIso (hs := hs) (ht := ht) e) =
      fiberFunctorPointIso (hs := hsb) (ht := htb) ((Over.map b).mapIso e) := by
  apply Iso.ext
  ext Y x
  apply Over.OverMorphism.ext
  rw [pathPushforward_apply_left, fiberFunctorPointIso_hom_app, fiberFunctorPointIso_hom_app]
  change (e.inv.left ≫ (pullbackFiberEquiv b s (s ≫ b) rfl Y x).left) ≫ _ =
    e.inv.left ≫ x.left
  rw [Category.assoc, pullbackFiberEquiv_apply_left_fst]

end Langlands.AlgebraicGeometry.FiniteEtale
