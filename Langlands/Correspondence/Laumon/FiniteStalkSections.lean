import Langlands.Correspondence.Laumon.CoefficientSectionsDetection
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.SepClosedProjective
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FinitelyPresentedStalk
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleStratum
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.HomologyCoherence
import WeilConjectures.CategoryTheory.DerivedCategory.ProjectiveSingleCoyoneda
import WeilConjectures.CategoryTheory.ModuleObjects.RegularEndBijective
import WeilConjectures.CategoryTheory.RingObjects.Condensed.ContinuousMapGlobalSections
import WeilConjectures.WeilObject.Sheaf.Stalk
import Langlands.CategoryTheory.RightDerivedSectionsTransfer

/-!
# Finite stalk cohomology on a separably closed point

Let `T` be a finite discrete commutative ring and `F` a separably closed field. For a complex `D`
of sheaves of `T`-modules on `(Spec F)_proét` and `π : Spec F ⟶ Spec ℤ`, the `n`-th cohomology of
the coefficient complex `RΓ(Spec ℤ, Rπ_* D)` is, as an abelian group, `Hom(Λ_F, Hⁿ D)`, where
`Λ_F` is the regular module object. Consequently it is finite when `D` is bounded constructible
(`Langlands.Henniart.Laumon.finite_pointSectionsCohomology_of_boundedConstructible`), and an
endomorphism of `D` acting trivially on `Hⁿ D` acts trivially on it
(`Langlands.Henniart.Laumon.pointSectionsCohomologyMap_eq_id`).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing CategoryTheory.MonObj

variable (T : Type) [TopologicalSpace T] [CommRing T] [IsTopologicalRing T] [DiscreteTopology T]
  [Finite T]

section Sections

variable (Y : Scheme.{u})

/-- The sections at the final object of `Y_proét` of the sheaf of `T`-modules attached to a
module object over the condensed coefficient ring of `T`. -/
abbrev finiteCoefficientSections :
    CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
        (condensedRingObj (Profinite.continuousMapRingObj T) Y) ⥤
      ModuleCat.{u + 1} (ULift.{u + 1} T) :=
  (finiteCoefficientModEquivalence Y T).functor ⋙
    (sheafSections (Scheme.ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1} T))).obj
      (op (Scheme.ProEt.mk (𝟙 Y)))

/-- The module object attached to the constant sheaf `T̲`. -/
abbrev finiteConstantModule :
    CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) Y) :=
  (finiteCoefficientModEquivalence Y T).inverse.obj
    ((constantSheaf (Scheme.ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1} T))).obj
      (ModuleCat.of (ULift.{u + 1} T) (ULift.{u + 1} T)))

/-- The underlying abelian groups of the coefficient sections `Γ(Y, -)` and of the
`T`-module sections `Γ(Y, Φ(-))` agree: both are `Hom(Λ_Y, -)`. -/
def coefficientSectionsForgetIso :=
  (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl) :
      _ ≅ preadditiveCoyoneda.obj (op (Mod.regular (condensedRingObj
        (Profinite.continuousMapRingObj T) Y)))) ≪≫
    preadditiveCoyoneda.mapIso (regularIsoInverseConstant T Y).op.symm ≪≫
    (constantSheafCompInverseAdjunction Y T).preadditiveCoyonedaObjIso
      (ModuleCat.of (ULift.{u + 1} T) (ULift.{u + 1} T)) ≪≫
    Functor.isoWhiskerLeft _ (ModuleCat.preadditiveCoyonedaObjSelfIso (ULift.{u + 1} T))

/-- The `n`-th cohomology of the derived coefficient sections, as an abelian group, is
`Hom(Φ⁻¹(T̲)[0], -⟦n⟧)`. -/
def coefficientSectionsHomologyIso (n : ℤ) :=
  Langlands.CategoryTheory.rightDerivedHomologyForget₂Iso (finiteCoefficientSections T Y)
    (condensedRingCoefficientSections (Profinite.continuousMapRingObj T) Y)
    (constantSheafCompInverseAdjunction Y T) (coefficientSectionsForgetIso T Y) n

end Sections


section PointSections

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {F : Type u} [CommRing F]

/-- The `n`-th cohomology of the coefficient complex `RΓ(Spec ℤ, Rπ_* D)` of a complex `D` on a
point `Spec F`, for `π : Spec F ⟶ Spec ℤ`. For `D = Lx^* C` it is `pointStalkCohomology`. -/
abbrev pointSectionsCohomology
    (D : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of F)))
      Ab.{u + 1}) (condensedRingObj Λ (Spec (.of F))))) (n : ℤ) :=
  (DerivedCategory.homologyFunctor _ n).obj
    ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.obj
      (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj D))

/-- The map induced on `pointSectionsCohomology` by a morphism of complexes on `Spec F`. -/
abbrev pointSectionsCohomologyMap
    {D D' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of F)))
      Ab.{u + 1}) (condensedRingObj Λ (Spec (.of F))))} (φ : D ⟶ D') (n : ℤ) :
    pointSectionsCohomology Λ D n ⟶ pointSectionsCohomology Λ D' n :=
  (DerivedCategory.homologyFunctor _ n).map
    ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map
      (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).map φ))

end PointSections

section Point

variable {F : Type u} [CommRing F] (hF : IsField F) (hsep : letI := hF.toField; IsSepClosed F)
include hF hsep

omit [DiscreteTopology T] in
/-- On a separably closed point `Spec F`, the endomorphisms of the regular module object
`Λ_F = C(-, T)_F` form a finite set: they are the multiplications by the constants `T`. -/
theorem finite_hom_regular_regular_point :
    Finite (Mod.regular (condensedRingObj (Profinite.continuousMapRingObj T) (Spec (.of F))) ⟶
      Mod.regular (condensedRingObj (Profinite.continuousMapRingObj T) (Spec (.of F)))) := by
  let := hF.toField
  have := isEquivalence_upperStarFromPointMod (Ω := F) (Profinite.continuousMapRingObj T)
  have hE := (upperStarFromPoint (Spec (.of F))).bijective_regularEndRingHom_comp_mapFunctor
    (Profinite.continuousMapRingObj T)
    (Functor.FullyFaithful.ofFullyFaithful
      (upperStarFromPointMod (Profinite.continuousMapRingObj T) (Spec (.of F))))
  have : Finite (End (Mod.regular (condensedRingObj (Profinite.continuousMapRingObj T)
      (Spec (.of F))))) :=
    Finite.of_surjective _ (hE.2.comp (Profinite.continuousMapConstRingHom_surjective T))
  exact Finite.of_equiv _ End.homEquiv

omit [DiscreteTopology T] in
/-- On a separably closed point, morphisms from `Λ_F` to a finitely presented module object form a
finite set. -/
theorem finite_hom_regular_of_isFinitelyPresented
    {M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of F))) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) (Spec (.of F)))}
    (hM : Mod.IsFinitelyPresented _ M) :
    Finite (Mod.regular (condensedRingObj (Profinite.continuousMapRingObj T) (Spec (.of F))) ⟶
      M) := by
  obtain ⟨n, m, f, ⟨e⟩⟩ := hM
  let := hF.toField
  have : Projective (Mod.regular (condensedRingObj (Profinite.continuousMapRingObj T)
      (Spec (.of F)))) := projective_regular_of_isSepClosed (k := F) _
  have := finite_hom_regular_regular_point T hF hsep
  have := Langlands.CategoryTheory.finite_hom_biproduct (Mod.regular (condensedRingObj
    (Profinite.continuousMapRingObj T) (Spec (.of F))))
    (fun _ : Fin n ↦ Mod.regular (condensedRingObj (Profinite.continuousMapRingObj T)
      (Spec (.of F))))
  have := Langlands.CategoryTheory.finite_hom_of_epi (Mod.regular (condensedRingObj
    (Profinite.continuousMapRingObj T) (Spec (.of F)))) (cokernel.π f ≫ e.inv)
  exact this

omit hF hsep in
/-- The derived pullback of the constant module object `Φ⁻¹(T̲)` on `Spec ℤ` to `Spec F` is the
regular module object `Λ_F`, placed in degree `0`. -/
def singleRegularIsoLeftDerivedUpperStar :
    (DerivedCategory.singleFunctor _ 0).obj
        (Mod.regular (condensedRingObj (Profinite.continuousMapRingObj T) (Spec (.of F)))) ≅
      L((toSpecZ (Spec (.of F)))^*⟦Profinite.continuousMapRingObj T⟧).obj
        ((DerivedCategory.singleFunctor _ 0).obj (finiteConstantModule T specZ)) :=
  (DerivedCategory.singleFunctor _ 0).mapIso
      ((upperStarObjRegularIso _ (toSpecZ (Spec (.of F)))).symm ≪≫
        ((toSpecZ (Spec (.of F)))^*⟦Profinite.continuousMapRingObj T⟧).mapIso
          (regularIsoInverseConstant T specZ)) ≪≫
    (leftDerivedUpperStarSingleIso _ (toSpecZ (Spec (.of F))) _).symm

/-- **Stalk sections on a separably closed point.** For `π : Spec F ⟶ Spec ℤ` with `F` separably
closed, the `n`-th cohomology of `RΓ(Spec ℤ, Rπ_* D)` is finite exactly when `Hom(Λ_F, Hⁿ D)` is. -/
theorem finite_pointSectionsCohomology_iff (n : ℤ)
    (D : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of F)))
      Ab.{u + 1}) (condensedRingObj (Profinite.continuousMapRingObj T) (Spec (.of F))))) :
    Finite (pointSectionsCohomology (Profinite.continuousMapRingObj T) D n) ↔
      Finite (Mod.regular (condensedRingObj (Profinite.continuousMapRingObj T) (Spec (.of F))) ⟶
        (DerivedCategory.homologyFunctor _ n).obj D) := by
  let := hF.toField
  have := (derivedUpperStarLowerStarAdjunction (Profinite.continuousMapRingObj T)
    (toSpecZ (Spec (.of F)))).left_adjoint_additive
  have : Projective (Mod.regular (condensedRingObj (Profinite.continuousMapRingObj T)
      (Spec (.of F)))) := projective_regular_of_isSepClosed (k := F) _
  exact Langlands.CategoryTheory.finite_homology_rightDerivedFunctor_obj_comp_iff
    (finiteCoefficientSections T specZ)
    (condensedRingCoefficientSections (Profinite.continuousMapRingObj T) specZ)
    (constantSheafCompInverseAdjunction specZ T) (coefficientSectionsForgetIso T specZ)
    (derivedUpperStarLowerStarAdjunction (Profinite.continuousMapRingObj T)
      (toSpecZ (Spec (.of F)))) _ (singleRegularIsoLeftDerivedUpperStar T (F := F)) n D

/-- An endomorphism of `D` acting trivially on `Hⁿ D` acts trivially on the `n`-th cohomology of
`RΓ(Spec ℤ, Rπ_* D)`. -/
theorem pointSectionsCohomologyMap_eq_id (n : ℤ)
    {D : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of F)))
      Ab.{u + 1}) (condensedRingObj (Profinite.continuousMapRingObj T) (Spec (.of F))))}
    (φ : D ⟶ D) (hφ : (DerivedCategory.homologyFunctor _ n).map φ = 𝟙 _) :
    pointSectionsCohomologyMap (Profinite.continuousMapRingObj T) φ n = 𝟙 _ := by
  let := hF.toField
  have := (derivedUpperStarLowerStarAdjunction (Profinite.continuousMapRingObj T)
    (toSpecZ (Spec (.of F)))).left_adjoint_additive
  have : Projective (Mod.regular (condensedRingObj (Profinite.continuousMapRingObj T)
      (Spec (.of F)))) := projective_regular_of_isSepClosed (k := F) _
  exact Langlands.CategoryTheory.homology_rightDerivedFunctor_map_comp_eq_id
    (finiteCoefficientSections T specZ)
    (condensedRingCoefficientSections (Profinite.continuousMapRingObj T) specZ)
    (constantSheafCompInverseAdjunction specZ T) (coefficientSectionsForgetIso T specZ)
    (derivedUpperStarLowerStarAdjunction (Profinite.continuousMapRingObj T)
      (toSpecZ (Spec (.of F)))) _ (singleRegularIsoLeftDerivedUpperStar T (F := F)) n φ hφ

/-- **Finite stalks on a separably closed point.** For a bounded constructible complex `D` of
sheaves of `T`-modules on `Spec F`, `F` separably closed and `T` finite, the cohomology of
`RΓ(Spec ℤ, Rπ_* D)` is finite in every degree. -/
theorem finite_pointSectionsCohomology_of_boundedConstructible
    {D : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of F)))
      Ab.{u + 1}) (condensedRingObj (Profinite.continuousMapRingObj T) (Spec (.of F))))}
    (hD : boundedConstructible (condensedRingObj (Profinite.continuousMapRingObj T)
      (Spec (.of F))) D) (n : ℤ) :
    Finite (pointSectionsCohomology (Profinite.continuousMapRingObj T) D n) := by
  obtain ⟨a, b, f, ⟨e⟩⟩ := isFinitelyPresented_upperStar_of_isConstructibleModuleObject
    (Profinite.continuousMapRingObj T) hF hsep
    (((mem_boundedConstructible_iff _ _).1 hD).2 n) (𝟙 _)
  refine (finite_pointSectionsCohomology_iff T hF hsep n D).2
    (finite_hom_regular_of_isFinitelyPresented T hF hsep ⟨a, b, f, ⟨?_⟩⟩)
  exact ((CondensedRing.upperStarId _ _).app _).symm ≪≫ e

end Point

end Langlands.Henniart.Laumon
