import Langlands.Correspondence.Laumon.TraitSpecializationAdjunction
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenClosedTriangle

/-!
# Localization of the arithmetic specialization cone

The cone of the specialization arrow has zero closed restriction. The open–closed triangle
then identifies it with the extension by zero of its generic restriction. This gives the
specialization triangle `Lb^* Li^* K ⟶ K ⟶ Dj_! C ⟶` of Fu (2014), Lemma 4.1, and its
naturality.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

set_option maxHeartbeats 60000

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k]

local notation "DΛ[" Λ ", " X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))
local notation "T₀" => endTrait k FourierEnd.zero
local notation "η₀" => puncturedEnd k FourierEnd.zero
local notation "j₀" => puncturedEndToTrait k FourierEnd.zero
local notation "i₀" => endClosedPoint k
local notation "b₀" => endTraitBase k

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The closed restriction of the specialization arrow is invertible. -/
theorem isIso_closedPullback_traitSpecializationMap (K : DΛ[Λ, T₀])
    (h : IsIso (traitSectionsRestriction Λ K)) :
    IsIso (L((i₀)^*⟦Λ⟧).map (traitSpecializationMap Λ K h)) :=
  (congrArg IsIso (leftDerivedUpperStar_map_traitSpecializationMap Λ K h)).mpr
    (inferInstance : IsIso (traitClosedPullbackIso Λ (L((i₀)^*⟦Λ⟧).obj K)).hom)

/-- The cone of specialization has zero closed restriction. -/
theorem isZero_closedPullback_traitSpecializationCone (K : DΛ[Λ, T₀])
    (h : IsIso (traitSectionsRestriction Λ K)) :
    IsZero (L((i₀)^*⟦Λ⟧).obj (traitSpecializationCone Λ K h).obj₃) :=
  (Triangle.isZero₃_iff_isIso₁ _
    (L((i₀)^*⟦Λ⟧).map_distinguished _ (chosenCoconeTriangle_distinguished _))).2
    (isIso_closedPullback_traitSpecializationMap Λ K h)

/-- The counit of `Dj_! ⊣ Lj^*` is the extension-by-zero map `traitSpecializationExtension`. -/
theorem traitSpecializationExtension_eq_counit (K : DΛ[Λ, T₀])
    (h : IsIso (traitSectionsRestriction Λ K)) :
    traitSpecializationExtension Λ K h =
      (derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ j₀).counit.app
        (traitSpecializationCone Λ K h).obj₃ :=
  rfl

/-- Open–closed localization identifies the arithmetic specialization cone with generic
extension by zero. -/
theorem isIso_traitSpecializationExtension_of_isCompl [IsClosedImmersion i₀] [QuasiCompact j₀]
    (hij : IsCompl (Set.range (i₀).base) (Set.range (j₀).base)) (K : DΛ[Λ, T₀])
    (h : IsIso (traitSectionsRestriction Λ K)) : IsIso (traitSpecializationExtension Λ K h) := by
  obtain ⟨δ, hT⟩ := exists_distTriang_openClosed_derived Λ j₀ i₀ hij
    (traitSpecializationCone Λ K h).obj₃
  exact (congrArg IsIso (traitSpecializationExtension_eq_counit Λ K h)).mpr
    ((Triangle.isZero₃_iff_isIso₁ _ hT).1
      (Functor.map_isZero R((i₀)_*⟦Λ⟧) (isZero_closedPullback_traitSpecializationCone Λ K h)))

/-- The open-extension form of the specialization triangle is distinguished. -/
theorem traitSpecializationTriangle_distinguished (K : DΛ[Λ, T₀])
    (h : IsIso (traitSectionsRestriction Λ K))
    (h₀ : IsIso (traitSpecializationExtension Λ K h)) :
    traitSpecializationTriangle Λ K h h₀ ∈ distTriang _ :=
  isomorphic_distinguished _ (chosenCoconeTriangle_distinguished (traitSpecializationMap Λ K h)) _
    (Triangle.isoMk (traitSpecializationTriangle Λ K h h₀) (traitSpecializationCone Λ K h)
      (Iso.refl _) (Iso.refl _) (@asIso _ _ _ _ (traitSpecializationExtension Λ K h) h₀)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.assoc _ _ _).trans
        ((congrArg (fun φ => (traitSpecializationCone Λ K h).mor₂ ≫ φ)
          (@IsIso.inv_hom_id _ _ _ _ (traitSpecializationExtension Λ K h) h₀)).trans
          ((Category.comp_id _).trans (Category.id_comp _).symm)))
      ((congrArg (fun φ => (traitSpecializationExtension Λ K h ≫
          (traitSpecializationCone Λ K h).mor₃) ≫ φ)
          (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)))

/-- A map of input complexes extends to a map of specialization triangles. -/
theorem isTraitSpecializationNatural (K K' : DΛ[Λ, T₀]) (g : K ⟶ K')
    (h : IsIso (traitSectionsRestriction Λ K)) (h' : IsIso (traitSectionsRestriction Λ K'))
    (h₀ : IsIso (traitSpecializationExtension Λ K h))
    (h₀' : IsIso (traitSpecializationExtension Λ K' h')) :
    IsTraitSpecializationNatural Λ K K' g h h' h₀ h₀' := by
  let a := L((b₀)^*⟦Λ⟧).map (L((i₀)^*⟦Λ⟧).map g)
  have h₁ : traitSpecializationMap Λ K h ≫ g = a ≫ traitSpecializationMap Λ K' h' :=
    (traitSpecializationMap_naturality Λ g h h').symm
  obtain ⟨c, h₂, h₃⟩ := complete_distinguished_triangle_morphism _ _
    (traitSpecializationTriangle_distinguished Λ K h h₀)
    (traitSpecializationTriangle_distinguished Λ K' h' h₀') a g h₁
  exact ⟨⟨a, g, c, h₁, h₂, h₃⟩, rfl, rfl⟩

/-- The unit comparing generic pullback with the pullback of generic extension by zero
is invertible on the geometric generic fibre. -/
theorem isIso_traitGenericFibreUnit (D : DΛ[Λ, η₀]) : IsIso (traitGenericFibreUnit Λ D) := by
  have hu : IsIso (derivedOpenImmersionLowerShriekUpperStarAdjunction Λ j₀).unit :=
    Adjunction.isIso_mapDerivedCategoryAdjunction_unit
      (openImmersionLowerShriekUpperStarAdjunction Λ j₀)
  have h₁ : IsIso ((derivedOpenImmersionLowerShriekUpperStarAdjunction Λ j₀).unit.app D ≫
      (leftDerivedUpperStarIsoMapDerivedCategory_of_isOpenImmersion Λ j₀).inv.app
        (D((j₀)_!open⟦Λ⟧).obj D)) :=
    IsIso.comp_isIso' (NatIso.isIso_app_of_isIso _ D) inferInstance
  exact IsIso.comp_isIso'
    (L((traitGeometricGenericPoint k)^*⟦Λ⟧).mapIso (@asIso _ _ _ _ _ h₁)).isIso_hom
    (IsIso.comp_isIso' (NatIso.inv_app_isIso _ _) (NatIso.hom_app_isIso _ _))

end Langlands.Henniart.Laumon
