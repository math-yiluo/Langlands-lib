import Langlands.Correspondence.Laumon.LocalFourierKernelSpecialStalk
import Langlands.Correspondence.Laumon.LocalTameFourier
import Langlands.Correspondence.Laumon.VanishingStalkActionComparison

/-!
# Local Fourier stalks computed by nearby cycles

At the closed pair, the vanishing stalk of a local Fourier kernel is
identified with its nearby stalk. This isomorphism intertwines the
arithmetic actions for every compatible system of vanishing-cycle maps,
including on the degree-one stalk defining the local Fourier transform.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

set_option quotPrecheck false

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Comparison

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ)) (φ : LocalFourierPhase)

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "DΛ[" X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))
local notation "η" => puncturedEnd k FourierEnd.zero

local notation "f" => localFourierChart k
local notation "ι₀" => endStrictRingHom k
local notation "i" => (traitNearbyModel ι₀ f).i
local notation "p" => strictChartProjection ι₀ f

/-- The strict special restriction of a local Fourier kernel has zero stalk at every
point whose image misses the open of definition of the phase. -/
theorem isZero_localFourierKernel_pointStalk_of_disjoint (C : DΛ[η]) {F : Type u} [CommRing F]
    (y : Spec (.of F) ⟶ strictChartSpecial ι₀ f)
    (hy : Disjoint (Set.range (φ.inclusion k).base) (Set.range (y ≫ i ≫ p).base)) :
    IsZero (L((y)^*⟦Λ⟧).obj (L((i)^*⟦Λ⟧).obj
      (strictChartPullback Λ ι₀ f ((localFourierKernel ℓ ψ φ).obj C)))) := by
  let g := y ≫ i ≫ p
  let M := (D((puncturedEndToTrait k .zero)_!open⟦Λ⟧) ⋙
    L((φ.inclusion k ≫ localFourierSource k)^*⟦Λ⟧) ⋙
    tensorRight (L((φ.planeMap k)^*⟦Λ⟧).obj (arithmeticFourierKernel k ℓ ψ).obj)).obj C
  let B := (D((φ.inclusion k)_!open⟦Λ⟧)).obj M
  have hz := Langlands.ProEtale.isZero_leftDerivedUpperStar_obj_shift_openImmersionLowerShriek
    Λ (φ.inclusion k) g hy M 0
  exact hz.of_iso
    (L((y)^*⟦Λ⟧).mapIso ((leftDerivedUpperStarComp Λ i p).app B).symm ≪≫
      ((leftDerivedUpperStarComp Λ y (i ≫ p)).app B).symm ≪≫
      L((g)^*⟦Λ⟧).mapIso ((shiftFunctorZero _ ℤ).app B).symm)

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
private theorem localFourierStrictPoint_comp_projection :
    localFourierStrictPoint k ≫ i ≫ p =
      Spec.map (CommRingCat.ofHom (strictResidueBaseHom k)) ≫ localFourierClosedPoint k := by
  simp only [localFourierStrictPoint, rationalStrictChartPoint, traitNearbyModel,
    NearbyCyclesModel.galoisLayer, strictChartModel, pullback.lift_fst_assoc, pullback.lift_fst]

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
theorem disjoint_range_localFourierInclusion_strictPoint :
    Disjoint (Set.range (φ.inclusion k).base)
      (Set.range (localFourierStrictPoint k ≫ i ≫ p).base) := by
  rw [localFourierStrictPoint_comp_projection, Scheme.Hom.comp_base, TopCat.coe_comp]
  exact (disjoint_range_localFourierInclusion_closedPoint k φ).mono_right
    (Set.range_comp_subset_range _ _)

/-- The chosen specialization triangle of the unshifted local Fourier kernel over the
strict target trait. -/
abbrev localFourierTriangle (C : DΛ[η]) :=
  chartVanishingTriangle Λ f (strictChartPullback Λ ι₀ f ((localFourierKernel ℓ ψ φ).obj C))

/-- Degree-one nearby cohomology of the local Fourier kernel at the closed pair,
computed on the second vertex of the specialization triangle. -/
abbrev localFourierNearbyStalk (C : DΛ[η]) :=
  pointStalkCohomology Λ f (localFourierTriangle ℓ ψ φ C).obj₂ (localFourierStrictPoint k) 1

/-- The canonical arithmetic action on the degree-one nearby stalk. -/
abbrev localFourierNearbyStalkAction (C : DΛ[η]) (σ : Gal(endGenericClosure k/endField k)) :
    localFourierNearbyStalk ℓ ψ φ C ⟶ localFourierNearbyStalk ℓ ψ φ C :=
  (DerivedCategory.homologyFunctor _ 1).map
    (rationalPointStalkAction Λ (localFourierTriangle ℓ ψ φ C).obj₂
      (nearbyCyclesTriangleAction Λ f ((localFourierKernel ℓ ψ φ).obj C))
      (localFourierClosedPoint k) (localFourierClosedPoint_chart k) σ)

theorem isIso_localFourierStrictPoint_mor₂ (C : DΛ[η]) :
    IsIso (L((localFourierStrictPoint k)^*⟦Λ⟧).map (localFourierTriangle ℓ ψ φ C).mor₂) :=
  isIso_pointMap_vanishingTriangle_mor₂ Λ ((localFourierKernel ℓ ψ φ).obj C)
    (localFourierStrictPoint k)
    (isZero_localFourierKernel_pointStalk_of_disjoint ℓ ψ φ C (localFourierStrictPoint k)
      (disjoint_range_localFourierInclusion_strictPoint φ))

/-- The nearby-to-vanishing map identifies the degree-one nearby stalk
with the local Fourier transform. -/
def localFourierNearbyComparisonIso (C : DΛ[η]) :
    localFourierNearbyStalk ℓ ψ φ C ≅ localFourierStalk ℓ ψ φ C :=
  pointStalkCohomologyIsoOfIsIso Λ (localFourierStrictPoint k)
    (localFourierTriangle ℓ ψ φ C).mor₂ (isIso_localFourierStrictPoint_mor₂ ℓ ψ φ C) 1

/-- The comparison is compatible with every local Fourier system. -/
theorem localFourierNearbyComparisonIso_equivariant (C : DΛ[η]) (S : LocalFourierSystem k)
    (σ : Gal(endGenericClosure k/endField k)) :
    localFourierNearbyStalkAction ℓ ψ φ C σ ≫ (localFourierNearbyComparisonIso ℓ ψ φ C).hom =
      (localFourierNearbyComparisonIso ℓ ψ φ C).hom ≫ localFourierStalkAction ℓ ψ φ S C σ := by
  simp only [localFourierNearbyStalkAction, localFourierStalkAction,
    rationalPointStalkAction_eq_pointStalkAction, localFourierNearbyComparisonIso]
  exact pointStalkCohomologyIsoOfIsIso_equivariant Λ (localFourierStrictPoint k)
    (nearbyCyclesTriangleAction Λ f ((localFourierKernel ℓ ψ φ).obj C))
    (S.1.act Λ ((localFourierKernel ℓ ψ φ).obj C)) (localFourierTriangle ℓ ψ φ C).mor₂
    (isIso_localFourierStrictPoint_mor₂ ℓ ψ φ C) 1 σ (strictRingGalois_comp_endStrictRingHom σ)
    (strictResidueGalois (k := k) σ)
    (rationalStrictChartPoint_galois (localFourierClosedPoint k)
      (localFourierClosedPoint_chart k) σ)
    (nearbyToVanishing_semilinear_of_isAction Λ ((localFourierKernel ℓ ψ φ).obj C)
      (S.1.act Λ ((localFourierKernel ℓ ψ φ).obj C))
      (S.2.2.1.1 Λ ((localFourierKernel ℓ ψ φ).obj C)) σ
      (strictRingGalois_comp_endStrictRingHom σ))

end Comparison

end Langlands.Henniart.Laumon
