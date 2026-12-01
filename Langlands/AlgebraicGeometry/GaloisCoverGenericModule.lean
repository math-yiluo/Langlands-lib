import Langlands.MathlibBase
import Langlands.AlgebraicGeometry.GaloisCoverModuleFiber
import Langlands.Sheaf.PointActionModules
import WeilConjectures.AlgebraicGeometry.GaloisPointGeometricComparison
import WeilConjectures.AlgebraicGeometry.Sites.GaloisModule

/-!
# The Galois module of the sheaf associated with a representation of a Galois group

Let `c` be a Galois cover `π : P ⟶ V` with finite group `P`, `N` a finite `Λ`-linear
representation of `P`, `K` a field, `Ω` a separably closed extension of `K` and
`η : Spec K ⟶ V`. The fibre at weil-conjectures' Galois point `Spec Ω ⟶ Spec K`
(`AlgebraicGeometry.Scheme.galoisPoint K Ω`) of the pullback along `η` of the associated module
sheaf `(c.associatedModuleFunctorOver Λ).obj N` is a representation of `Gal(Ω/K)`
(`Langlands.Sheaf.PointActionModules.fiberRepresentation` for the action
`AlgebraicGeometry.Scheme.galoisPointAct K Ω`). This module identifies it with `N`.

## Main definitions and results

* `AlgebraicGeometry.Etale.toPresheafFiber_upperStarCompSheafFiberIso_hom_app`: for
  `f : Y ⟶ X`, a geometric point `y` of `Y` and an étale sheaf `G` on `X`, the identification
  `(f^* G)_y ≅ G_{y ≫ f}` of weil-conjectures (`Etale.upperStarCompSheafFiberIso`) sends the germ
  of the pullback of a section of `G` over `U` at `(U ×_X Y, (ū, y))` to its germ at `(U, ū)`.
* `genericFiberIso`: the fibre at the Galois point of the pullback along `η` is the fibre at
  `Spec Ω ⟶ Spec K ⟶ V` of the presheaf of equivariant sections; `genericFiberIso_hom_apply`
  computes it on germs.
* `genericFiberEquiv`: for a point `p₀ : Spec Ω ⟶ P` above `Spec Ω ⟶ Spec K ⟶ V`, the
  composite with evaluation of germs at `p₀` (`fiberEvalEquiv` of
  `Langlands.AlgebraicGeometry.GaloisCoverModuleFiber`) is a `Λ`-linear equivalence with `N`.
* `genericFiberEquiv_fiberRepresentation`: if `σ ∈ Gal(Ω/K)` moves `p₀` by the deck
  transformation `γ` (`Spec σ ≫ p₀ = p₀ ≫ γ`), then `σ` acts on the fibre as `ρ(γ⁻¹)` acts on
  `N`.

## Implementation notes

The file sets `backward.isDefEq.respectTransparency false`, which the germ computations with
fibre functors of sheaves of modules need in order to elaborate.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u' u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry

section Germ

variable (A : Type u') [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [HasSmallSiteSheafify A]
  {X Y : Scheme.{u}} (f : Y ⟶ X) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (y : Spec (.of Ω) ⟶ Y)

open Scheme in
/-- **Germs of pulled-back sections.** For `f : Y ⟶ X`, a geometric point `y` of `Y` and an
étale sheaf `G` on `X`, the identification `(f^* G)_y ≅ G_{y ≫ f}`
(`Etale.upperStarCompSheafFiberIso`) sends the germ of the pullback of a section `a ∈ G(U)` at
the pointed étale neighbourhood `(U ×_X Y, (ū, y))` to the germ of `a` at `(U, ū)`. -/
lemma Etale.toPresheafFiber_upperStarCompSheafFiberIso_hom_app
    (G : Sheaf X.smallEtaleTopology A) (U : X.Etale)
    (ū : (pointSmallEtale (y ≫ f)).fiber.obj U) :
    ((Etale.upperStarLowerStarAdjunction A f).unit.app G).hom.app (op U) ≫
        (pointSmallEtale y).toPresheafFiber (f.Etale.obj U)
          ((pointSmallEtaleFiberEtaleIso f y).inv.app U ū) ((Etale.upperStar A f).obj G).obj ≫
        ((Etale.upperStarCompSheafFiberIso A f y).app G).hom =
      (pointSmallEtale (y ≫ f)).toPresheafFiber U ū G.obj := by
  rw [← Category.assoc]
  apply (Iso.eq_comp_inv _).1
  simp only [Etale.upperStarCompSheafFiberIso, Iso.app_inv, Iso.trans_inv, Iso.symm_inv,
    NatTrans.comp_app, Functor.isoWhiskerRight_inv, Functor.whiskerRight_app,
    Category.assoc]
  rw [GrothendieckTopology.Point.toPresheafFiber_sheafFiberIso_inv_app_assoc]
  rw [GrothendieckTopology.Point.toPresheafFiber_sheafFiberComapIso_hom_app_assoc]
  rw [show (pointSmallEtale y).sheafFiber.map _ =
    (pointSmallEtale y).presheafFiber.map _ from rfl,
    GrothendieckTopology.Point.toPresheafFiber_naturality]
  have hu := Adjunction.unit_leftAdjointUniq_hom_app
    (Functor.sheafAdjunctionContinuous
      (MorphismProperty.Over.pullback @Etale ⊤ f) A
      (X.smallGrothendieckTopology (P := @Etale))
      (Y.smallGrothendieckTopology (P := @Etale)))
    (Etale.upperStarLowerStarAdjunction A f) G
  have huU := NatTrans.congr_app (Sheaf.hom_ext_iff.1 hu) (op U)
  rw [← Category.assoc, ← huU]
  rfl

end Germ

namespace Scheme.GaloisCover

open Langlands.Sheaf.PointActionModules

variable {V : Scheme.{u}} {P : Type u} [Group P] [Finite P]
  (c : Scheme.GaloisCover (ULift.{u + 1} P) V)
  (K : Type u) [Field K] (Ω : Type u) [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
  (η : Spec (.of K) ⟶ V) (Λ : Type (u + 1)) [CommRing Λ] (N : Rep.{u + 1} Λ P)

local instance : PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget (ModuleCat.{u + 1} Λ)) :=
  preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} _

/-- The fibre at the Galois point `Spec Ω ⟶ Spec K` of the pullback along `η : Spec K ⟶ V` of
the associated module sheaf of `N` is the fibre at the geometric point `Spec Ω ⟶ V` of the
presheaf of equivariant sections. -/
def genericFiberIso :
    ((galoisPoint K Ω).presheafFiber (A := ModuleCat.{u + 1} Λ)).obj
        ((Etale.upperStar (ModuleCat.{u + 1} Λ) η).obj
          ((c.associatedModuleFunctorOver Λ).obj N)).obj ≅
      ((pointSmallEtale (specAlgebraMap K Ω ≫ η)).presheafFiber (A := ModuleCat.{u + 1} Λ)).obj
        (c.equivariantModulePresheafOver Λ N) :=
  ((pointSmallEtale (specAlgebraMap K Ω)).uliftSheafFiberIso.{u + 1}
      (ModuleCat.{u + 1} Λ)).app _ ≪≫
    (Etale.upperStarCompSheafFiberIso (ModuleCat.{u + 1} Λ) η (specAlgebraMap K Ω)).app _ ≪≫
    (asIso (((pointSmallEtale (specAlgebraMap K Ω ≫ η)).presheafFiber
      (A := ModuleCat.{u + 1} Λ)).map
        (toSheafify V.smallEtaleTopology (c.equivariantModulePresheafOver Λ N)))).symm

/-- The germ at `(W ×_V Spec K, (w, Spec Ω))` of the pullback of the sheafification of an
equivariant section `z` over `W` corresponds to the germ of `z` at `(W, w)`. -/
lemma toPresheafFiber_genericFiberIso_hom (W : V.Etale)
    (w : (pointSmallEtale (specAlgebraMap K Ω ≫ η)).fiber.obj W) :
    (toSheafify V.smallEtaleTopology (c.equivariantModulePresheafOver Λ N)).app (op W) ≫
      ((Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) η).unit.app
        ((c.associatedModuleFunctorOver Λ).obj N)).hom.app (op W) ≫
      (galoisPoint K Ω).toPresheafFiber (η.Etale.obj W)
        (ULift.up ((pointSmallEtaleFiberEtaleIso η (specAlgebraMap K Ω)).inv.app W w))
        ((Etale.upperStar (ModuleCat.{u + 1} Λ) η).obj
          ((c.associatedModuleFunctorOver Λ).obj N)).obj ≫
      (c.genericFiberIso K Ω η Λ N).hom =
    (pointSmallEtale (specAlgebraMap K Ω ≫ η)).toPresheafFiber W w
      (c.equivariantModulePresheafOver Λ N) := by
  have h₁ := GrothendieckTopology.Point.toPresheafFiber_uliftSheafFiberIso_hom_app
    (pointSmallEtale (specAlgebraMap K Ω)) (ModuleCat.{u + 1} Λ)
    ((Etale.upperStar (ModuleCat.{u + 1} Λ) η).obj ((c.associatedModuleFunctorOver Λ).obj N))
    (η.Etale.obj W) ((pointSmallEtaleFiberEtaleIso η (specAlgebraMap K Ω)).inv.app W w)
  have h₂ := Etale.toPresheafFiber_upperStarCompSheafFiberIso_hom_app (ModuleCat.{u + 1} Λ) η
    (specAlgebraMap K Ω) ((c.associatedModuleFunctorOver Λ).obj N) W w
  have h₃ : (toSheafify V.smallEtaleTopology (c.equivariantModulePresheafOver Λ N)).app (op W) ≫
      (pointSmallEtale (specAlgebraMap K Ω ≫ η)).toPresheafFiber W w
        (sheafify V.smallEtaleTopology (c.equivariantModulePresheafOver Λ N)) ≫
      inv (((pointSmallEtale (specAlgebraMap K Ω ≫ η)).presheafFiber
        (A := ModuleCat.{u + 1} Λ)).map
          (toSheafify V.smallEtaleTopology (c.equivariantModulePresheafOver Λ N))) =
      (pointSmallEtale (specAlgebraMap K Ω ≫ η)).toPresheafFiber W w
        (c.equivariantModulePresheafOver Λ N) := by
    rw [← GrothendieckTopology.Point.toPresheafFiber_naturality_assoc, IsIso.hom_inv_id,
      Category.comp_id]
  simp only [genericFiberIso, Iso.trans_hom, Iso.symm_hom, asIso_inv]
  erw [reassoc_of% h₁]
  exact (congrArg ((toSheafify V.smallEtaleTopology (c.equivariantModulePresheafOver Λ N)).app
    (op W) ≫ ·) ((reassoc_of% h₂) _)).trans h₃

lemma genericFiberIso_hom_apply (W : V.Etale)
    (w : (pointSmallEtale (specAlgebraMap K Ω ≫ η)).fiber.obj W)
    (z : (c.equivariantModulePresheafOver Λ N).obj (op W)) :
    (c.genericFiberIso K Ω η Λ N).hom
        ((galoisPoint K Ω).toPresheafFiber (η.Etale.obj W)
          (ULift.up ((pointSmallEtaleFiberEtaleIso η (specAlgebraMap K Ω)).inv.app W w))
          ((Etale.upperStar (ModuleCat.{u + 1} Λ) η).obj
            ((c.associatedModuleFunctorOver Λ).obj N)).obj
          (((Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) η).unit.app
            ((c.associatedModuleFunctorOver Λ).obj N)).hom.app (op W)
            ((toSheafify V.smallEtaleTopology (c.equivariantModulePresheafOver Λ N)).app
              (op W) z))) =
      (pointSmallEtale (specAlgebraMap K Ω ≫ η)).toPresheafFiber W w
        (c.equivariantModulePresheafOver Λ N) z := by
  have h := ConcreteCategory.congr_hom (c.toPresheafFiber_genericFiberIso_hom K Ω η Λ N W w) z
  simp only [ConcreteCategory.comp_apply] at h
  exact h

variable {K Ω η} (p₀ : Spec (.of Ω) ⟶ c.P) (hp₀ : p₀ ≫ c.π = specAlgebraMap K Ω ≫ η)

/-- **The generic Galois module of the associated module sheaf.** For a geometric point
`p₀ : Spec Ω ⟶ P` above `Spec Ω ⟶ Spec K ⟶ V`, the fibre at the Galois point of the pullback
to `Spec K` of the associated module sheaf of a finite representation `N` is `N`, by evaluation
of germs at `p₀`. -/
def genericFiberEquiv [Finite N.V] :
    ((galoisPoint K Ω).presheafFiber (A := ModuleCat.{u + 1} Λ)).obj
        ((Etale.upperStar (ModuleCat.{u + 1} Λ) η).obj
          ((c.associatedModuleFunctorOver Λ).obj N)).obj ≃ₗ[Λ] N.V :=
  (c.genericFiberIso K Ω η Λ N).toLinearEquiv ≪≫ₗ c.fiberEvalEquiv p₀ hp₀ Λ N

lemma genericFiberEquiv_germ [Finite N.V] (W : V.Etale)
    (w : (pointSmallEtale (specAlgebraMap K Ω ≫ η)).fiber.obj W)
    (z : (c.equivariantModulePresheafOver Λ N).obj (op W)) :
    c.genericFiberEquiv Λ N p₀ hp₀
        ((galoisPoint K Ω).toPresheafFiber (η.Etale.obj W)
          (ULift.up ((pointSmallEtaleFiberEtaleIso η (specAlgebraMap K Ω)).inv.app W w))
          ((Etale.upperStar (ModuleCat.{u + 1} Λ) η).obj
            ((c.associatedModuleFunctorOver Λ).obj N)).obj
          (((Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) η).unit.app
            ((c.associatedModuleFunctorOver Λ).obj N)).hom.app (op W)
            ((toSheafify V.smallEtaleTopology (c.equivariantModulePresheafOver Λ N)).app
              (op W) z))) =
      c.sectionEval p₀ hp₀ Λ N W w z := by
  change c.fiberEval p₀ hp₀ Λ N ((c.genericFiberIso K Ω η Λ N).hom _) = _
  rw [genericFiberIso_hom_apply]
  exact ConcreteCategory.congr_hom (c.toPresheafFiber_fiberEval p₀ hp₀ Λ N W w) z

/-- **Galois action on the generic Galois module.** If `σ ∈ Gal(Ω/K)` moves `p₀` by the deck
transformation `γ`, i.e. `Spec σ ≫ p₀ = p₀ ≫ γ`, then under `genericFiberEquiv` the action of
`σ` on the fibre at the Galois point becomes the action of `γ⁻¹` on `N`. -/
lemma genericFiberEquiv_fiberRepresentation [Finite N.V] (σ : Gal(Ω/K)) (γ : P)
    (hγ : (galoisOverHom σ).left ≫ p₀ = p₀ ≫ c.smul ⟨γ⟩)
    (v : ((galoisPoint K Ω).presheafFiber (A := ModuleCat.{u + 1} Λ)).obj
        ((Etale.upperStar (ModuleCat.{u + 1} Λ) η).obj
          ((c.associatedModuleFunctorOver Λ).obj N)).obj) :
    c.genericFiberEquiv Λ N p₀ hp₀
        (fiberRepresentation (galoisPoint K Ω) (galoisPointAct K Ω) Λ
          ((Etale.upperStar (ModuleCat.{u + 1} Λ) η).obj
            ((c.associatedModuleFunctorOver Λ).obj N)).obj σ v) =
      N.ρ γ⁻¹ (c.genericFiberEquiv Λ N p₀ hp₀ v) := by
  obtain ⟨W, w, z, hz⟩ := (pointSmallEtale (specAlgebraMap K Ω ≫ η)).toPresheafFiber_jointly_surjective
    ((c.genericFiberIso K Ω η Λ N).hom v)
  have hv := (c.genericFiberIso_hom_apply K Ω η Λ N W w z).trans hz
  replace hv := (c.genericFiberIso K Ω η Λ N).toLinearEquiv.injective hv
  subst hv
  let e := pointSmallEtaleFiberEtaleIso η (specAlgebraMap K Ω)
  let w' : (pointSmallEtale (specAlgebraMap K Ω ≫ η)).fiber.obj W :=
    e.hom.app W (galoisOverHom σ ≫ e.inv.app W w)
  have hx : (galoisPointAct K Ω σ).asHom.app (η.Etale.obj W) (ULift.up (e.inv.app W w)) =
      ULift.up (e.inv.app W w') := by
    refine ULift.ext ?_
    rw [galoisPointAct_app_down]
    exact (e.hom_inv_id_app_apply W _).symm
  have hw' : w'.left = (galoisOverHom σ).left ≫ w.left := by
    change (galoisOverHom σ ≫ e.inv.app W w).left ≫ pullback.fst W.hom η = _
    rw [Over.comp_left, Category.assoc, pointSmallEtaleFiberEtaleIso_inv_app_left_fst]
  rw [fiberRepresentation_toPresheafFiber, hx, genericFiberEquiv_germ, genericFiberEquiv_germ]
  exact c.sectionEval_comp p₀ hp₀ Λ N _ γ hγ W w w' hw' z

end Scheme.GaloisCover

end AlgebraicGeometry
