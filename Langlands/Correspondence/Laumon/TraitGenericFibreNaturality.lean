import Langlands.Correspondence.Laumon.FiniteVanishingStalkRamification
import Langlands.Correspondence.Laumon.TraitGenericFibreAction
import Langlands.Tactic.ApplyUnchecked

/-!
# Naturality of the geometric generic fibre comparison

The comparison from the geometric generic fibre of a complex on the punctured origin
trait to the nearby stalk of its extension by zero is natural in that complex.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Functor Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

set_option maxHeartbeats 400000

variable {k : Type u} [Field k]
variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

local notation "DΛ[" Λ ", " X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))
local notation "T₀" => endTrait k FourierEnd.zero
local notation "η₀" => puncturedEnd k FourierEnd.zero
local notation "j₀" => puncturedEndToTrait k FourierEnd.zero
local notation "f₀" => (𝟙 (endTrait k FourierEnd.zero))
local notation "ι₀" => endStrictRingHom k
local notation "M₀" => traitNearbyModel ι₀ f₀
local notation "x₀" => traitStrictClosedPoint (k := k)
set_option quotPrecheck false in
local notation "Sections" => (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor

private abbrev genericPushforward :
    DΛ[Λ, traitNearbyGeneric ι₀ f₀] ⥤ DΛ[Λ, specZ] :=
  R((toSpecZ (traitNearbyGeneric ι₀ f₀))_*⟦Λ⟧)

/-- Derived coefficient sections of the pullback to the geometric generic fibre. -/
def traitGenericFibreFunctor : DΛ[Λ, η₀] ⥤ DerivedCategory (ModuleCat.{u + 1} (MonObj.Γ Λ)) :=
  L((traitGeometricGenericPoint k)^*⟦Λ⟧) ⋙ genericPushforward (k := k) Λ ⋙ Sections

/-- The coefficient complex of the nearby stalk at the rational closed point on the
identity chart. -/
def traitNearbyStalkFunctor : DΛ[Λ, T₀] ⥤ DerivedCategory (ModuleCat.{u + 1} (MonObj.Γ Λ)) :=
  L((strictChartProjection ι₀ f₀)^*⟦Λ⟧) ⋙ (M₀).nearbyCycles Λ ⋙ pointStalkFunctor Λ x₀

private def parameterTransport {A C E : Type*} [Category C] [Category E]
    (F : A → C ⥤ E) {a b : A} (h : a = b) : F a ⟶ F b where
  app X := eqToHom (congrArg (fun c => (F c).obj X) h)
  naturality _ _ _ := by
    subst b
    simp

private def genericUnit :
    L((traitGeometricGenericPoint k)^*⟦Λ⟧) ⟶
      D((j₀)_!open⟦Λ⟧) ⋙ L((strictChartProjection ι₀ f₀)^*⟦Λ⟧) ⋙ L(((M₀).ε)^*⟦Λ⟧) :=
  whiskerRight
      ((derivedOpenImmersionLowerShriekUpperStarAdjunction Λ j₀).unit ≫
        whiskerLeft D((j₀)_!open⟦Λ⟧)
          (leftDerivedUpperStarIsoMapDerivedCategory_of_isOpenImmersion Λ j₀).inv)
      L((traitGeometricGenericPoint k)^*⟦Λ⟧) ≫
    whiskerLeft D((j₀)_!open⟦Λ⟧)
      ((leftDerivedUpperStarCompOfEq Λ (traitGeometricGenericPoint_comp (k := k))).inv ≫
        (leftDerivedUpperStarComp Λ (M₀).ε (strictChartProjection ι₀ f₀)).hom)

private def sectionsRestriction {G X S Y : Scheme.{u}} (j : G ⟶ X) (i : S ⟶ X) (x : Y ⟶ S) :
    R((toSpecZ G)_*⟦Λ⟧) ⟶ R((j)_*⟦Λ⟧) ⋙ L((i)^*⟦Λ⟧) ⋙ L((x)^*⟦Λ⟧) ⋙ R((toSpecZ Y)_*⟦Λ⟧) :=
  parameterTransport (fun h => R((h)_*⟦Λ⟧)) (comp_toSpecZ j).symm ≫
    (rightDerivedLowerStarComp Λ j (toSpecZ X)).inv ≫
    whiskerLeft R((j)_*⟦Λ⟧)
      (whiskerRight (derivedUpperStarLowerStarAdjunction Λ (x ≫ i)).unit R((toSpecZ X)_*⟦Λ⟧)) ≫
    whiskerLeft (R((j)_*⟦Λ⟧) ⋙ L((x ≫ i)^*⟦Λ⟧))
      (rightDerivedLowerStarComp Λ (x ≫ i) (toSpecZ X)).hom ≫
    whiskerLeft (R((j)_*⟦Λ⟧) ⋙ L((x ≫ i)^*⟦Λ⟧))
      (parameterTransport (fun h => R((h)_*⟦Λ⟧)) (comp_toSpecZ (x ≫ i))) ≫
    whiskerLeft R((j)_*⟦Λ⟧)
      (whiskerRight (leftDerivedUpperStarComp Λ x i).hom R((toSpecZ Y)_*⟦Λ⟧))

private def nearbySectionsRestriction :
    L((strictChartProjection ι₀ f₀)^*⟦Λ⟧) ⋙ L(((M₀).ε)^*⟦Λ⟧) ⋙
        genericPushforward (k := k) Λ ⟶
      L((strictChartProjection ι₀ f₀)^*⟦Λ⟧) ⋙ (M₀).nearbyCycles Λ ⋙
        L((x₀)^*⟦Λ⟧) ⋙ R((toSpecZ (Spec (.of (strictResidueRing k))))_*⟦Λ⟧) :=
  whiskerLeft (L((strictChartProjection ι₀ f₀)^*⟦Λ⟧) ⋙ L(((M₀).ε)^*⟦Λ⟧))
    (sectionsRestriction Λ (M₀).j (M₀).i x₀)

private theorem genericUnit_app (D : DΛ[Λ, η₀]) :
    (genericUnit (k := k) Λ).app D = traitGenericFibreUnit Λ D :=
  rfl

set_option maxHeartbeats 60000 in
private theorem nearbySectionsRestriction_app (B : DΛ[Λ, T₀]) :
    (nearbySectionsRestriction (k := k) Λ).app B = traitNearbySectionsRestriction Λ B := by
  apply_unchecked Eq.refl with [] using []

/-- The comparison to the nearby stalk of the open extension by zero as a natural
transformation. -/
def traitGenericFibreComparisonNatTrans :
    traitGenericFibreFunctor (k := k) Λ ⟶ D((j₀)_!open⟦Λ⟧) ⋙ traitNearbyStalkFunctor Λ :=
  whiskerRight
    (whiskerRight (genericUnit (k := k) Λ) (genericPushforward (k := k) Λ) ≫
      whiskerLeft D((j₀)_!open⟦Λ⟧) (nearbySectionsRestriction (k := k) Λ)) Sections

private theorem mapComp_congr {C E B : Type*} [Category C] [Category E] [Category B]
    (F : C ⥤ E) (H : E ⥤ B) {U V : C} {W : E}
    {a a' : U ⟶ V} {b b' : F.obj V ⟶ W} (ha : a = a') (hb : b = b') :
    H.map (F.map a ≫ b) = H.map (F.map a' ≫ b') := by
  subst a'
  subst b'
  rfl

set_option maxHeartbeats 60000 in
theorem traitGenericFibreComparisonNatTrans_app (D : DΛ[Λ, η₀]) :
    (traitGenericFibreComparisonNatTrans (k := k) Λ).app D = traitGenericFibreComparison Λ D := by
  have hu := genericUnit_app Λ D
  have hr := nearbySectionsRestriction_app Λ (D((j₀)_!open⟦Λ⟧).obj D)
  apply_unchecked mapComp_congr with [F := genericPushforward (k := k) Λ, H := (Sections),
    W := arithmeticNearbyStalkSections Λ (D((j₀)_!open⟦Λ⟧).obj D) x₀]
    using [hu, hr]

/-- Over a finite field, the geometric generic fibre comparison is a natural
isomorphism. -/
def traitGenericFibreComparisonNatIso [Finite k] :
    traitGenericFibreFunctor (k := k) Λ ≅ D((j₀)_!open⟦Λ⟧) ⋙ traitNearbyStalkFunctor Λ :=
  NatIso.ofComponents (traitGenericFibreComparisonIso Λ) fun f => by
    simpa only [traitGenericFibreComparisonNatTrans_app, traitGenericFibreComparisonIso_hom]
      using (traitGenericFibreComparisonNatTrans Λ).naturality f

@[simp]
theorem traitGenericFibreComparisonNatIso_app [Finite k] (D : DΛ[Λ, η₀]) :
    (traitGenericFibreComparisonNatIso (k := k) Λ).app D = traitGenericFibreComparisonIso Λ D :=
  rfl

end Langlands.Henniart.Laumon
