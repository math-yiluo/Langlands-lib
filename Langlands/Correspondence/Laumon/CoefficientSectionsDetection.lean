import Langlands.Correspondence.Laumon.NearbyCycles
import Langlands.CategoryTheory.RightDerivedSectionsDetection
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.ConstantRegular

/-!
# Detecting isomorphisms after derived coefficient sections, for finite coefficients

Let `T` be a finite discrete commutative ring, `Y` a scheme and `Λ_Y` the condensed coefficient
ring of `T` on `Y_proét`. The coefficient sections `Hom(Λ_Y, -)` of `Λ_Y`-module objects
(`AlgebraicGeometry.ProEtale.CondensedRing.condensedRingCoefficientSections`) have, as abelian
groups, the same underlying functor as `Γ ∘ Φ`, where `Φ` is the equivalence between `Λ_Y`-module
objects and sheaves of `T`-modules. The functor `Γ ∘ Φ` has the
exact left adjoint `Φ⁻¹ ∘ const`, which sends `T` to `Φ⁻¹(T̲)`.

Hence a morphism `φ : W₁ ⟶ W₂` of complexes of `Λ_Y`-module objects becomes invertible after the
derived coefficient sections as soon as post-composition with `φ⟦n⟧` is bijective on
`Hom(Φ⁻¹(T̲)[0], W₁⟦n⟧)` for every `n`
(`Langlands.Henniart.Laumon.isIso_condensedRingCoefficientSections_rightDerivedFunctor_map`).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

open scoped CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing CategoryTheory.MonObj

variable (T : Type) [TopologicalSpace T] [CommRing T] [IsTopologicalRing T] [DiscreteTopology T]
  [Finite T] (Y : Scheme.{u})

/-- **Detection after derived coefficient sections.** If post-composition with `φ⟦n⟧` is
bijective on `Hom(Φ⁻¹(T̲)[0], W₁⟦n⟧)` for every `n`, then the derived coefficient sections of
`φ` are an isomorphism. -/
theorem isIso_condensedRingCoefficientSections_rightDerivedFunctor_map
    {W₁ W₂ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) Y))} (φ : W₁ ⟶ W₂)
    (hφ : ∀ n : ℤ, Function.Bijective
      (fun c : (DerivedCategory.singleFunctor _ 0).obj
          ((finiteCoefficientModEquivalence Y T).inverse.obj
            ((constantSheaf (Scheme.ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1} T))).obj
              (ModuleCat.of (ULift.{u + 1} T) (ULift.{u + 1} T)))) ⟶ W₁⟦n⟧ ↦ c ≫ φ⟦n⟧')) :
    IsIso ((condensedRingCoefficientSections (Profinite.continuousMapRingObj T) Y).rightDerivedFunctor.map
      φ) := by
  refine Langlands.CategoryTheory.isIso_rightDerivedFunctor_map_of_forget₂Iso
    ((finiteCoefficientModEquivalence Y T).functor ⋙
      (sheafSections (Scheme.ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1} T))).obj
        (op (Scheme.ProEt.mk (𝟙 Y)))) _ ?_ φ
    (Langlands.CategoryTheory.isIso_rightDerivedFunctor_map_of_bijective _ _
      (constantSheafCompInverseAdjunction Y T) φ hφ)
  -- As abelian groups, the coefficient sections are morphisms out of the regular module, which
  -- is `Φ⁻¹(T̲)`; by adjunction these are the sections of `Φ(-)` at the terminal object.
  exact (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl) :
      _ ≅ preadditiveCoyoneda.obj (op (Mod.regular (condensedRingObj
        (Profinite.continuousMapRingObj T) Y)))) ≪≫
    preadditiveCoyoneda.mapIso (regularIsoInverseConstant T Y).op.symm ≪≫
    (constantSheafCompInverseAdjunction Y T).preadditiveCoyonedaObjIso
      (ModuleCat.of (ULift.{u + 1} T) (ULift.{u + 1} T)) ≪≫
    Functor.isoWhiskerLeft _ (ModuleCat.preadditiveCoyonedaObjSelfIso (ULift.{u + 1} T))

end Langlands.Henniart.Laumon
