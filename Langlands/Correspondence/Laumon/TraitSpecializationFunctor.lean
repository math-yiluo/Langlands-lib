import Langlands.CategoryTheory.DerivedCounitCone
import Langlands.CategoryTheory.DerivedFactorRealization
import Langlands.Correspondence.Laumon.ChartSpecializationRestriction
import Langlands.Correspondence.Laumon.EndTraitBoundary
import Langlands.Correspondence.Laumon.TraitSpecializationLocalization

/-! # The functorial arithmetic specialization cone -/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k]

local notation "DΛ[" Λ ", " X "]" => DerivedCategory (Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))
local notation "T₀" => endTrait k FourierEnd.zero
local notation "η₀" => puncturedEnd k FourierEnd.zero
local notation "b₀" => endTraitBase k
local notation "j₀" => puncturedEndToTrait k FourierEnd.zero

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The functorial cone of the counit `Lb^* Rb_* ⟶ 𝟭` on the origin trait. -/
def traitSpecializationCounitCone :
    Langlands.CategoryTheory.FunctorialCone (derivedUpperStarLowerStarAdjunction Λ b₀).counit :=
  Langlands.DerivedCone.counitFunctorialCone (upperStarLowerStarAdjunction Λ b₀)
    (asIso ((b₀)^*⟦Λ⟧).leftDerivedFunctorCounit) (derivedUpperStarLowerStarAdjunction Λ b₀)
    (Langlands.DerivedCone.counitCompat_derivedAdjunction (upperStarLowerStarAdjunction Λ b₀))

/-- The derived generic restriction of the functorial arithmetic specialization cone. -/
def traitSpecializationGenericConeFunctor : DΛ[Λ, T₀] ⥤ DΛ[Λ, η₀] :=
  (traitSpecializationCounitCone (k := k) Λ).functor ⋙ L((j₀)^*⟦Λ⟧)

private theorem map_homEquiv_symm_inv {C D : Type*} [Category C] [Category D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {X : C} {Y : D} (p : G.obj Y ⟶ X)
    [IsIso p] : F.map p ≫ (adj.homEquiv X Y).symm (inv p) = adj.counit.app Y := by
  rw [Adjunction.homEquiv_counit, ← F.map_comp_assoc, IsIso.hom_inv_id, F.map_id, Category.id_comp]

/-- When restriction of sections is invertible, the specialization and counit triangles
are isomorphic by the restriction on the first vertex and identity on the second. -/
def traitSpecializationCounitTriangleIso (K : DΛ[Λ, T₀])
    (h : IsIso (traitSectionsRestriction Λ K)) :
    (traitSpecializationCounitCone (k := k) Λ).triangle K ≅ traitSpecializationCone Λ K h := by
  let e := L((b₀)^*⟦Λ⟧).mapIso (@asIso _ _ _ _ (traitSectionsRestriction Λ K) h)
  refine isoTriangleOfIso₁₂ _ _ ((traitSpecializationCounitCone (k := k) Λ).triangle_distinguished K)
    (chosenCoconeTriangle_distinguished _) e (Iso.refl _) ?_
  change (derivedUpperStarLowerStarAdjunction Λ b₀).counit.app K ≫ 𝟙 K =
    L((b₀)^*⟦Λ⟧).map (traitSectionsRestriction Λ K) ≫ traitSpecializationMap Λ K h
  exact (Category.comp_id _).trans
    (map_homEquiv_symm_inv (derivedUpperStarLowerStarAdjunction Λ b₀)
      (traitSectionsRestriction Λ K)).symm

/-- Objectwise comparison of the functorial generic cone with the generic restriction of the
chosen specialization cone. -/
def traitSpecializationGenericConeIso (K : DΛ[Λ, T₀])
    (h : IsIso (traitSectionsRestriction Λ K)) :
    (traitSpecializationGenericConeFunctor (k := k) Λ).obj K ≅ traitSpecializationGenericCone Λ K h :=
  L((j₀)^*⟦Λ⟧).mapIso (Triangle.π₃.mapIso (traitSpecializationCounitTriangleIso Λ K h))

/-- If restriction of sections is invertible, the arithmetic specialization cone is the
extension by zero of its generic restriction, via the adjunction counit. -/
theorem isIso_traitSpecializationCounitConeExtension (K : DΛ[Λ, T₀])
    (h : IsIso (traitSectionsRestriction Λ K)) :
    IsIso ((derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ j₀).counit.app
      ((traitSpecializationCounitCone (k := k) Λ).functor.obj K)) := by
  let adj := derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ j₀
  let e := Triangle.π₃.mapIso (traitSpecializationCounitTriangleIso Λ K h)
  have h₀ := isIso_traitSpecializationExtension_of_isCompl Λ
    (isCompl_endClosedPoint_puncturedEndToTrait k FourierEnd.zero) K h
  have hε : IsIso (adj.counit.app (traitSpecializationCone Λ K h).obj₃) :=
    (congrArg IsIso (traitSpecializationExtension_eq_counit Λ K h)).mp h₀
  have he := adj.counit.naturality e.hom
  exact (isIso_iff_of_comm_sq he.symm (Functor.map_isIso _ e.hom) e.isIso_hom).2 hε

end Langlands.Henniart.Laumon
