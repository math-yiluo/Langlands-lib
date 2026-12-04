import Langlands.Correspondence.Laumon.TraitSpecialization
import Langlands.Correspondence.Laumon.EndTraitBoundary
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenClosedConservative
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleUpperStar

/-!
# Fibres of the arithmetic specialization triangle

The strict special fibre of the identity chart of the origin trait lies over the rational
closed point, so the vanishing-cycles triangle of a generic extension by zero has zero first
vertex and its second arrow `Ψ ⟶ Φ` is invertible. With `ℚ̄_ℓ` coefficients the generic cone of
specialization of a bounded constructible complex is bounded constructible.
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
local notation "f₀" => (𝟙 (endTrait k FourierEnd.zero))
local notation "ι₀" => endStrictRingHom k

variable (k) in
/-- The geometric special point of the strict trait lies over the rational closed point of the
end trait. -/
theorem strictTraitSpecialPoint_comp_endStrictRingHom :
    strictTraitSpecialPoint k ≫ Spec.map (CommRingCat.ofHom (endStrictRingHom k)) =
      Spec.map (CommRingCat.ofHom (strictResidueBaseHom k)) ≫ endClosedPoint k :=
  (Spec.map_comp (CommRingCat.ofHom (endStrictRingHom k))
      (CommRingCat.ofHom (strictResidue k))).symm.trans
    ((congrArg (fun h : endRing k →+* strictResidueRing k => Spec.map (CommRingCat.ofHom h))
      (strictResidue_comp_endStrictRingHom k)).trans
      (Spec.map_comp (CommRingCat.ofHom (endResidue k))
        (CommRingCat.ofHom (strictResidueBaseHom k))))

/-- The strict special fibre of a chart `f` maps to the end trait through its rational closed
point. -/
theorem traitNearbyModel_i_projection_comp {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k))) :
    (traitNearbyModel ι₀ f).i ≫ strictChartProjection ι₀ f ≫ f =
      (pullback.snd (strictChartStructure ι₀ f) (strictTraitSpecialPoint k) ≫
        Spec.map (CommRingCat.ofHom (strictResidueBaseHom k))) ≫ i₀ := by
  change pullback.fst (strictChartStructure ι₀ f) (strictTraitSpecialPoint k) ≫
      pullback.fst f (Spec.map (CommRingCat.ofHom ι₀)) ≫ f = _
  have h₁ : pullback.fst f (Spec.map (CommRingCat.ofHom ι₀)) ≫ f =
      strictChartStructure ι₀ f ≫ Spec.map (CommRingCat.ofHom ι₀) :=
    pullback.condition
  have h₂ : pullback.fst (strictChartStructure ι₀ f) (strictTraitSpecialPoint k) ≫
      strictChartStructure ι₀ f =
        pullback.snd (strictChartStructure ι₀ f) (strictTraitSpecialPoint k) ≫
          strictTraitSpecialPoint k :=
    pullback.condition
  exact (congrArg (pullback.fst (strictChartStructure ι₀ f) (strictTraitSpecialPoint k) ≫ ·)
    h₁).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Spec.map (CommRingCat.ofHom ι₀)) h₂).trans ((Category.assoc _ _ _).trans
        ((congrArg (pullback.snd (strictChartStructure ι₀ f) (strictTraitSpecialPoint k) ≫ ·)
          (strictTraitSpecialPoint_comp_endStrictRingHom k)).trans (Category.assoc _ _ _).symm))))

variable (k) in
/-- The strict special fibre of the identity chart maps to the origin trait through its rational
closed point. -/
theorem traitStrictSpecial_projection :
    (traitNearbyModel ι₀ f₀).i ≫ strictChartProjection ι₀ f₀ =
      (pullback.snd (strictChartStructure ι₀ f₀) (strictTraitSpecialPoint k) ≫
        Spec.map (CommRingCat.ofHom (strictResidueBaseHom k))) ≫ i₀ :=
  (congrArg (fun φ => (traitNearbyModel ι₀ f₀).i ≫ φ)
    (Category.comp_id (strictChartProjection ι₀ f₀)).symm).trans
    (traitNearbyModel_i_projection_comp f₀)

variable (k) in
/-- The strict special fibre of the identity chart misses the generic point of the trait. -/
theorem disjoint_range_puncturedEndToTrait_traitStrictSpecial :
    Disjoint (Set.range (j₀).base)
      (Set.range ((traitNearbyModel ι₀ f₀).i ≫ strictChartProjection ι₀ f₀).base) := by
  rw [traitStrictSpecial_projection, Scheme.Hom.comp_base, TopCat.coe_comp]
  exact (isCompl_endClosedPoint_puncturedEndToTrait k FourierEnd.zero).disjoint.symm.mono_right
    (Set.range_comp_subset_range _ _)

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The strict special fibre of a generic extension by zero vanishes. -/
theorem isZero_strictSpecialPullback_openImmersionLowerShriek (C : DΛ[Λ, η₀]) :
    IsZero (L(((traitNearbyModel ι₀ f₀).i)^*⟦Λ⟧).obj
      (strictChartPullback Λ ι₀ f₀ (D((j₀)_!open⟦Λ⟧).obj C))) :=
  (isZero_leftDerivedUpperStar_obj_openImmersionLowerShriek_of_disjoint Λ j₀
    ((traitNearbyModel ι₀ f₀).i ≫ strictChartProjection ι₀ f₀)
    (disjoint_range_puncturedEndToTrait_traitStrictSpecial k) C).of_iso
    ((leftDerivedUpperStarComp Λ (traitNearbyModel ι₀ f₀).i
      (strictChartProjection ι₀ f₀)).app _).symm

/-- For a generic extension by zero, the map from nearby to vanishing cycles on the identity
chart is invertible. -/
theorem isIso_chartVanishingTriangle_mor₂_openImmersionLowerShriek (C : DΛ[Λ, η₀]) :
    IsIso (chartVanishingTriangle Λ (ι := ι₀) f₀
      (strictChartPullback Λ ι₀ f₀ (D((j₀)_!open⟦Λ⟧).obj C))).mor₂ :=
  (Triangle.isZero₁_iff_isIso₂ _ (chosenCoconeTriangle_distinguished _)).1
    (isZero_strictSpecialPullback_openImmersionLowerShriek Λ C)

section Constructible

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- With `ℚ̄_ℓ` coefficients, the generic cone of specialization of a bounded constructible complex
is bounded constructible. -/
theorem boundedConstructible_traitSpecializationGenericCone
    (K : DΛ[Profinite.padicAlgClRingObj.{u} ℓ, T₀])
    (hK : boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj.{u} ℓ) T₀) K)
    (h : IsIso (traitSectionsRestriction (Profinite.padicAlgClRingObj.{u} ℓ) K)) :
    boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj.{u} ℓ) η₀)
      (traitSpecializationGenericCone (Profinite.padicAlgClRingObj.{u} ℓ) K h) := by
  let Λ := Profinite.padicAlgClRingObj.{u} ℓ
  let Q := boundedConstructible (condensedRingObj Λ T₀)
  have : Q.IsTriangulated := isTriangulated_boundedConstructible_padicAlgClRingObj _ ℓ
  have h₁ : Q (traitClosedPullback Λ K) :=
    boundedConstructible_leftDerivedUpperStar_obj_of_scheme Λ b₀ _
      (boundedConstructible_leftDerivedUpperStar_obj_of_scheme Λ i₀ K hK)
  have h₃ : Q (traitSpecializationCone Λ K h).obj₃ :=
    Q.ext_of_isTriangulatedClosed₃ _
      (chosenCoconeTriangle_distinguished (traitSpecializationMap Λ K h)) h₁ hK
  exact boundedConstructible_leftDerivedUpperStar_obj_of_scheme Λ j₀ _ h₃

end Constructible

end Langlands.Henniart.Laumon
