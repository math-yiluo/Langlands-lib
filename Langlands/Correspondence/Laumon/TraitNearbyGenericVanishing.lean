import Langlands.Correspondence.Laumon.FourierFiniteGenericPoint
import Langlands.Correspondence.Laumon.TraitSpecialization
import WeilConjectures.SixFunctors.NearbyCycles.HomComp

/-!
# Nearby cycles of a complex vanishing on the punctured trait

For the identity chart of an end trait, the geometric generic fibre maps
through the arithmetic punctured trait. Its derived pullback kills any
complex with zero restriction to the punctured trait, so its nearby cycles
vanish.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

set_option quotPrecheck false

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k]

local notation "ι₀" => endStrictRingHom k
local notation "f₀" => 𝟙 (Spec (.of (endRing k)))
local notation "M" => traitNearbyModel ι₀ f₀
local notation "π" => strictChartProjection ι₀ f₀
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap (endField k) (endGenericClosure k)))

/-- In the strict identity chart, the geometric generic fibre maps to the
arithmetic trait through the punctured end. -/
theorem identityChartGenericToTrait_factors (e : FourierEnd) :
    (M).ε ≫ π = ((finiteFourierTargetGenericFibreIso k).hom ≫ g) ≫ puncturedEndToTrait k e :=
  (traitGeometricGenericPoint_comp (k := k)).symm

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- If the restriction of a complex on the trait to its punctured end is
zero, its nearby cycles on the identity chart vanish. -/
theorem isZero_identityChartNearbyCycles_of_isZero_punctured (e : FourierEnd)
    (B : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology (endTrait k e)) Ab.{u + 1})
      (condensedRingObj Λ (endTrait k e))))
    (hB : IsZero (L((puncturedEndToTrait k e)^*⟦Λ⟧).obj B)) :
    IsZero (chartNearbyCycles Λ ι₀ f₀ B) := by
  let a := (finiteFourierTargetGenericFibreIso k).hom ≫ g
  let b := puncturedEndToTrait k e
  have hz : IsZero (L((a ≫ b)^*⟦Λ⟧).obj B) :=
    (L((a)^*⟦Λ⟧).map_isZero hB).of_iso ((leftDerivedUpperStarComp Λ a b).app B)
  have hε : IsZero (L(((M).ε)^*⟦Λ⟧).obj (L((π)^*⟦Λ⟧).obj B)) :=
    hz.of_iso ((leftDerivedUpperStarCompOfEq Λ (identityChartGenericToTrait_factors k e)).app B).symm
  exact L(((M).i)^*⟦Λ⟧).map_isZero (R(((M).j)_*⟦Λ⟧).map_isZero hε)

end Langlands.Henniart.Laumon
