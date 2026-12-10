import Langlands.Geometry.LambdaAdicComparisonInputs
import Langlands.Cohomology.EtaleFiniteness.LocallyConstantValue
import Langlands.Shimura.Coefficients.SiteInverseImageTorsorProduct
import WeilConjectures.Mathlib.AlgebraicGeometry.Sites.EtalePoint

/-!
# Inverse image of lisse reduction systems

Inverse image along any morphism of schemes preserves lisse reduction systems: local
triviality pulls back along base change of étale neighbourhoods, and the geometric stalks
of an inverse image are the stalks at the composite geometric points.
-/

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open EtaleInverseImage EtaleFrobeniusCorrespondenceLefschetz

variable {R : Type u} [CommRing R]

/-- The geometric stalk of an inverse image is the stalk at the composite geometric point. -/
noncomputable def inverseImageSheafFiberIso {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X) :
    inverseImage f R ⋙ (Scheme.pointSmallEtale x).sheafFiber ≅
      (Scheme.pointSmallEtale (x ≫ f)).sheafFiber :=
  (Langlands.Shimura.Coefficients.SiteInverseImage.inverseImageStalkIso f.Etale R
      (inverseImageAdjunction f R) (Scheme.pointSmallEtale x)
      (Scheme.Hom.coverPreserving_etale f)).symm ≪≫
    GrothendieckTopology.Point.sheafFiberIso (Scheme.pointSmallEtaleComapIso f x)

/-- The preimage of `I • ⊤` under a linear equivalence is `I • ⊤`. -/
theorem comap_equiv_smul_top {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (e : M ≃ₗ[R] N) (I : Ideal R) :
    (I • ⊤ : Submodule R N).comap (e : M →ₗ[R] N) = I • ⊤ := by
  rw [Submodule.comap_equiv_eq_map_symm, Submodule.map_smul'', Submodule.map_top,
    LinearEquiv.range]

/-- Inverse image along any morphism of schemes preserves lisse reduction systems. -/
theorem lisseInverseImage : LisseInverseImageStatement.{u} := by
  intro 𝒪 _ _ X Y f S
  obtain ⟨h₁, h₂⟩ := S.property
  refine ⟨fun n x => ?_, fun Ω _ _ x n => ?_⟩
  · obtain ⟨U, r, ⟨u, hu⟩, ⟨e⟩⟩ := h₁ n (f.base x)
    have : Etale U.hom := U.prop
    obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback u x hu
    refine ⟨Scheme.Etale.mk (pullback.snd U.hom f), r, ⟨w, hw⟩, ⟨?_⟩⟩
    exact (inverseImageIsoRestriction (pullback.snd U.hom f) 𝒪).symm.app _ ≪≫
      (inverseImageComp 𝒪 f (pullback.snd U.hom f)).app _ ≪≫
      (inverseImageCongr 𝒪 (pullback.condition (f := U.hom) (g := f)).symm).app _ ≪≫
      (inverseImageComp 𝒪 U.hom (pullback.fst U.hom f)).symm.app _ ≪≫
      (inverseImage (pullback.fst U.hom f) 𝒪).mapIso
        ((inverseImageIsoRestriction U.hom 𝒪).app _ ≪≫ e) ≪≫
      (inverseImageConstantIso (pullback.fst U.hom f) 𝒪).app _
  · obtain ⟨hs, hk⟩ := h₂ Ω (x ≫ f) n
    have E : inverseImage f 𝒪 ⋙ (Scheme.pointSmallEtale x).sheafFiber ≅
        (Scheme.pointSmallEtale (x ≫ f)).sheafFiber := inverseImageSheafFiberIso f x
    let φ := S.obj.map (homOfLE n.le_succ).op
    have key : (Scheme.pointSmallEtale x).sheafFiber.map ((inverseImage f 𝒪).map φ) =
        (E.app (S.obj.obj (op (n + 1)))).hom ≫ (Scheme.pointSmallEtale (x ≫ f)).sheafFiber.map φ ≫
          (E.app (S.obj.obj (op n))).inv :=
      (NatIso.naturality_2 E φ).symm
    let eA := (E.app (S.obj.obj (op (n + 1)))).toLinearEquiv
    let eB := (E.app (S.obj.obj (op n))).toLinearEquiv
    have ht : ((Scheme.pointSmallEtale x).sheafFiber.map ((inverseImage f 𝒪).map φ)).hom =
        eB.symm.toLinearMap ∘ₗ
          ((Scheme.pointSmallEtale (x ≫ f)).sheafFiber.map φ).hom ∘ₗ eA.toLinearMap := by
      rw [key]
      rfl
    dsimp only
    change Function.Surjective
        ((Scheme.pointSmallEtale x).sheafFiber.map ((inverseImage f 𝒪).map φ)).hom ∧
      LinearMap.ker
        ((Scheme.pointSmallEtale x).sheafFiber.map ((inverseImage f 𝒪).map φ)).hom = _
    rw [ht]
    refine ⟨eB.symm.surjective.comp (hs.comp eA.surjective), ?_⟩
    rw [LinearEquiv.ker_comp, LinearMap.ker_comp, hk]
    exact comap_equiv_smul_top eA _

end Langlands.Geometry.LambdaAdicRealization
