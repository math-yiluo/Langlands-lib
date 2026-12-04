import Langlands.Correspondence.Laumon.PointStalkPullbackShift
import Langlands.Correspondence.Laumon.StationaryPhaseStalkCohomology
import Langlands.Correspondence.Laumon.StationaryPhaseTargetCohomology
import Langlands.Correspondence.Laumon.ArithmeticFourierConstantPunctured
import Langlands.Correspondence.Laumon.ArithmeticKummerFourierPunctured
import Langlands.Correspondence.Laumon.GeometricPointCoefficientSections
import Langlands.Correspondence.Laumon.WeaklyEtaleChartNearbyStalk
import Langlands.Correspondence.Laumon.LocalFourierNearby

/-!
# Vanishing of `F^(∞,∞')` for the trivial character

The arithmetic Fourier transform of the shifted constant line `𝟙[1]` is supported at the
origin of the dual line, so its nearby cycles at `∞'` vanish. By stationary phase every stalk of
the vanishing cycles of its Fourier kernel on the chart at `∞'` vanishes, in particular the stalk
at the point `(∞, s̄')`. The chart comparison at `(∞,∞')` identifies this stalk, in degree `-1`,
with the degree-one stalk of the local `(∞,∞')` transform of the trivial line, which therefore
vanishes.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Unit

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The complex of the constant lisse sheaf `ℚ̄_ℓ` is the unit of the derived category. -/
def lisseComplexUnitIso (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X] :
    (lisseComplex ℓ X (ProEtale.LisseSheaf.unit ℓ)).obj ≅
      𝟙_ (DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X))) :=
  (DerivedCategory.singleFunctor _ 0).mapIso (adicSheafEquivCondensedModTensorUnitIso ℓ X) ≪≫
    DerivedCategory.singleFunctorObjUnitIso _

end Unit

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

set_option quotPrecheck false

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "K₁" => (shiftFunctor (Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
  (1 : ℤ)).obj (𝟙_ (Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧))

/-- The restriction of the shifted constant line `𝟙[1]` to the punctured trait at infinity is
the shifted trivial input: a representative of the trivial line for the phase `(∞,∞')`. -/
def constantShiftInfinityRepresentative :
    L((puncturedEndToLine k .infinity)^*⟦Λ⟧).obj (K₁).obj ≅
      (localFourierInput ℓ (ProEtale.LisseSheaf.unit ℓ)) ⟦(1 : ℤ)⟧ :=
  let G := L((puncturedEndToLine k .infinity)^*⟦Λ⟧)
  G.mapIso (((boundedConstructible (condensedRingObj Λ (fourierLine k).left)).ι.commShiftIso
      (1 : ℤ)).app (𝟙_ _)) ≪≫
    (G.commShiftIso (1 : ℤ)).app _ ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso
      ((Functor.Monoidal.εIso G).symm ≪≫ (lisseComplexUnitIso ℓ _).symm)

private theorem derivedHomology_additive (C : Type*) [Category C] [Abelian C]
    [HasDerivedCategory C] (n : ℤ) :
    (DerivedCategory.homologyFunctor C n).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- For `ψ ≠ 1` the stalk cohomology of the nearby cycles at `∞'` of the transform of the
shifted constant line vanishes in every degree. -/
theorem isZero_infiniteFourierTargetNearbyStalkCohomology_constantShift
    (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1) (n : ℤ) :
    IsZero (pointStalkCohomology Λ (𝟙 (Spec (CommRingCat.of (endRing k))))
      (infiniteFourierTargetNearbyCycles ℓ ψ K₁) (finiteFourierTargetPoint k) n) := by
  let F := boundedConstructibleArithmeticFourier k ℓ ψ
  let j := fourierPuncturedInclusion k
  let U := boundedConstructibleUpperStar Λ ℓ j
  let M := F.obj K₁
  have h : IsZero (U.obj M) :=
    ((shiftFunctor _ (1 : ℤ)).map_isZero
      (isZero_arithmeticFourier_constant_punctured k ℓ ψ hψ)).of_iso
      (U.mapIso (arithmeticFourierShiftOneIso k ℓ ψ (𝟙_ _)) ≪≫
        (U.commShiftIso (1 : ℤ)).app (F.obj (𝟙_ _)))
  have hM : IsZero (L(((j).left)^*⟦Λ⟧).obj M.obj) :=
    ((boundedConstructible _).ι.map_isZero h).of_iso
      ((boundedConstructibleUpperStarCompatibility Λ ℓ j).app M).symm
  let g := IsOpenImmersion.lift (j).left (puncturedEndToLine k .dualInfinity)
    (range_puncturedEndToLine_subset k .dualInfinity)
  let a := Spec.map (CommRingCat.ofHom (algebraMap (endField k) (endGenericClosure k)))
  have hg₁ : g ≫ (j).left = puncturedEndToLine k .dualInfinity := IsOpenImmersion.lift_fac _ _ _
  have hg : (a ≫ g) ≫ (j).left = infiniteFourierGenericToLine k := by
    rw [Category.assoc, hg₁]
    rfl
  let D := L((infiniteFourierGenericToLine k)^*⟦Λ⟧).obj M.obj
  have hz : IsZero D :=
    (L((a ≫ g)^*⟦Λ⟧).map_isZero hM).of_iso ((leftDerivedUpperStarCompOfEq Λ hg).app M.obj)
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n
  have : (DerivedCategory.homologyFunctor (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (Spec (CommRingCat.of (endGenericClosure k)))) Ab.{u + 1})
      (condensedRingObj Λ (Spec (CommRingCat.of (endGenericClosure k))))) n).Additive :=
    derivedHomology_additive _ n
  have hD : IsZero ((DerivedCategory.homologyFunctor _ n).obj D) :=
    Functor.map_isZero _ hz
  have hF : IsField (endGenericClosure k) := Field.toIsField _
  have : IsSepClosed (endGenericClosure k) := IsSepClosure.sep_closed (endField k)
  have hsep : letI := hF.toField; IsSepClosed (endGenericClosure k) := IsField.isSepClosed_toField
  let Γη := condensedRingCoefficientSections Λ (Spec (CommRingCat.of (endGenericClosure k)))
  have hSections : IsZero (H.obj (Γη.rightDerivedFunctor.obj D)) :=
    (Γη.map_isZero hD).of_iso ((pointCoefficientSectionsHomologyIso Λ hF hsep n).app D).symm
  exact hSections.of_iso (H.mapIso (infiniteFourierTargetStalkGenericSectionsIso ℓ ψ K₁))

omit [Fintype k] in
/-- The image of the closed pair in the global chart at `(∞,∞')` lies over the special point of
the target trait at `∞'`. -/
theorem localFourierGlobalStrictPoint_infinityInfinity_comp :
    localFourierGlobalStrictPoint k .infinityInfinity ≫ infiniteFourierChartSpecialMap k =
      finiteFourierTargetPoint k :=
  (rationalStrictChartPoint_comp_strictChartSpecialMap
      (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
      (Category.comp_id _) _ _).trans
    (rationalStrictChartPoint_congr (localFourierGlobalPoint_comp k .infinityInfinity) _ _)

/-- Given stationary phase at `∞'`, the stalk at `(∞, s̄')` of the vanishing cycles of the Fourier
kernel of the shifted constant line on the chart at `∞'` vanishes in every degree. -/
theorem isZero_localFourierGlobalStalkCohomology_constantShift
    (hP : FourierInfinityStationaryPhaseStatement.{u}) (ψ : AddChar k (PadicAlgCl ℓ))
    (hψ : ψ ≠ 1) (n : ℤ) :
    IsZero (pointStalkCohomology Λ
      (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
      (infiniteFourierChartVanishingCycles ℓ ψ K₁)
      (localFourierGlobalStrictPoint k .infinityInfinity) n) := by
  obtain ⟨-, S, -, hS⟩ := hP k ℓ ψ hψ
  exact isZero_infiniteFourierChartStalkCohomology_of_stationaryPhase ℓ ψ S K₁ (hS K₁) n
    (isZero_infiniteFourierTargetNearbyStalkCohomology_constantShift ℓ ψ hψ n) _
    localFourierGlobalStrictPoint_infinityInfinity_comp

/-- Given the chart comparison and stationary phase at `∞'`, the local Fourier transform
`F^(∞,∞')` of the trivial line vanishes (Laumon (2.5.3.1)(i), p. 165). -/
theorem isZero_localFourierInfinityInfinity_unit
    (hC : LocalFourierChartComparisonStatement.{u})
    (hP : FourierInfinityStationaryPhaseStatement.{u}) (ψ : AddChar k (PadicAlgCl ℓ))
    (hψ : ψ ≠ 1) :
    IsZero (localFourierInfinityInfinity ℓ ψ (ProEtale.LisseSheaf.unit ℓ)) := by
  obtain ⟨-, S, T, bc, -, hK⟩ := hC k ℓ ψ .infinityInfinity
  obtain ⟨t, -, hV⟩ := hK K₁
  obtain ⟨θ, -, hiso, -⟩ := hV (ProEtale.LisseSheaf.unit ℓ)
    (constantShiftInfinityRepresentative ℓ)
  let Θ := asIso (localFourierChartComparison ℓ ψ .infinityInfinity T bc K₁
    (LocalFourierRepresentative.shiftedSourceIso ℓ
      (φ := .infinityInfinity) (constantShiftInfinityRepresentative ℓ)).hom t θ)
  let m := strictChartSpecialMap (endStrictRingHom k)
    (localFourierGlobalChartMap k .infinityInfinity)
    (localFourierGlobalChartMap_comp k .infinityInfinity)
  have hg := isZero_localFourierGlobalStalkCohomology_constantShift ℓ hP ψ hψ (-1)
  have h₁ : IsZero (pointStalkCohomology Λ (localFourierChart k)
      (L((m)^*⟦Λ⟧).obj (localFourierGlobalVanishingCycles ℓ ψ .infinityInfinity K₁))
      (localFourierStrictPoint k) (-1)) :=
    hg.of_iso (pointStalkCohomologyPullbackIso Λ (localFourierChart k)
      (LocalFourierPhase.infinityInfinity.globalChart k) m
      (localFourierGlobalVanishingCycles ℓ ψ .infinityInfinity K₁) (localFourierStrictPoint k)
      (localFourierGlobalStrictPoint k .infinityInfinity)
      (localFourierStrictPoint_comp k .infinityInfinity) (-1))
  have h₂ := h₁.of_iso
    (pointStalkCohomologyMapIso Λ (localFourierChart k) Θ (localFourierStrictPoint k) (-1)).symm
  exact h₂.of_iso (pointStalkCohomologyShiftIso Λ (localFourierChart k) _
    (localFourierStrictPoint k) 2 (-1) 1 (by norm_num)).symm

/-- Given the chart comparison and stationary phase at `∞'`, the degree-one nearby stalk of the
local `(∞,∞')` kernel of the trivial line vanishes. -/
theorem isZero_localFourierNearbyStalk_unit_infinityInfinity
    (hC : LocalFourierChartComparisonStatement.{u})
    (hP : FourierInfinityStationaryPhaseStatement.{u}) (ψ : AddChar k (PadicAlgCl ℓ))
    (hψ : ψ ≠ 1) :
    IsZero (localFourierNearbyStalk ℓ ψ .infinityInfinity
      (localFourierInput ℓ (ProEtale.LisseSheaf.unit ℓ))) :=
  (isZero_localFourierInfinityInfinity_unit ℓ hC hP ψ hψ).of_iso
    (localFourierNearbyComparisonIso ℓ ψ .infinityInfinity _)

open scoped ZeroObject in
/-- The isomorphism `F^(∞,∞')(ℚ̄_ℓ) ≅ 0` for `ψ ≠ 1`, given the chart comparison and stationary
phase at `∞'`. -/
def localFourierInfinityInfinityUnitIsoZero
    (hC : LocalFourierChartComparisonStatement.{u})
    (hP : FourierInfinityStationaryPhaseStatement.{u}) (ψ : AddChar k (PadicAlgCl ℓ))
    (hψ : ψ ≠ 1) :
    localFourierInfinityInfinity ℓ ψ (ProEtale.LisseSheaf.unit ℓ) ≅ 0 :=
  (isZero_localFourierInfinityInfinity_unit ℓ hC hP ψ hψ).isoZero

end Langlands.Henniart.Laumon
