import Langlands.Correspondence.Laumon.FourierFiniteGenericPoint
import Langlands.Correspondence.Laumon.StrictlyHenselianDerivedSections

/-! # Coefficient sections of nearby cycles on the identity trait -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k] [Finite k]
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

local notation "S" => Spec (CommRingCat.of (endRing k))
local notation "ι" => endStrictRingHom k
local notation "f₀" => 𝟙 S
/-- The nearby stalk at the special point of the identity chart has the derived coefficient
sections of the pullback to the geometric generic point of the strict trait. -/
def identityTraitNearbySectionsIso
    (B : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology S) Ab.{u + 1})
      (condensedRingObj Λ S))) :
    pointStalkComplex Λ f₀ (chartNearbyCycles Λ ι f₀ B) (finiteFourierTargetPoint k) ≅
      (condensedRingCoefficientSections Λ (Spec (.of (endGenericClosure k)))).rightDerivedFunctor.obj
        (L((fourierStrictGenericPoint k)^*⟦Λ⟧).obj
          (L((Spec.map (CommRingCat.ofHom ι))^*⟦Λ⟧).obj B)) := by
  let M := traitNearbyModel ι f₀
  let g := (finiteFourierTargetChartIso k).hom
  let d := (finiteFourierTargetGenericFibreIso k).hom
  let s := strictTraitSpecialPoint k
  let x := finiteFourierTargetPoint k
  let a := Spec.map (CommRingCat.ofHom ι)
  let b := fourierStrictGenericPoint k
  let G (X : Scheme.{u}) := (condensedRingCoefficientSections Λ X).rightDerivedFunctor
  let Bη := L((M.ε)^*⟦Λ⟧).obj (strictChartPullback Λ ι f₀ B)
  let N := R((M.j)_*⟦Λ⟧).obj Bη
  letI := (isField_strictResidueRing (k := k)).toField
  have := isAlgClosed_endConstants k
  have : IsAlgClosed (strictResidueRing k) :=
    IsAlgClosed.of_ringEquiv (endConstants k) _ (strictConstantsResidueEquiv k)
  have hs : s ≫ inv g = x ≫ M.i := by
    apply (cancel_mono g).mp
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact (finiteFourierTargetPoint_comp_chartIso k).symm
  have ha : g ≫ a = strictChartProjection ι f₀ :=
    (pullback.condition (f := f₀) (g := a)).symm.trans (Category.comp_id _)
  have hb : d ≫ b = M.ε ≫ g := (finiteFourierTargetGenericFibreIso_comp k).symm
  have hη : d ≫ (b ≫ a) = M.ε ≫ strictChartProjection ι f₀ :=
    (Category.assoc d b a).symm.trans <| (congrArg (· ≫ a) hb).trans <|
      (Category.assoc M.ε g a).trans (congrArg (M.ε ≫ ·) ha)
  exact (rightDerivedLowerStarCompCoefficientSectionsIso Λ (toSpecZ _)).app _ ≪≫
    (G _).mapIso (((leftDerivedUpperStarComp Λ x M.i).app N).symm ≪≫
      (leftDerivedUpperStarCompOfEq Λ hs).app N) ≪≫
    (strictlyHenselianDerivedCoefficientSectionsIso Λ s
      (strictTraitSpecialPoint_closedPoint k)).app _ ≪≫
    derivedCoefficientSectionsUpperStarIsoOfIsIso Λ (inv g) N ≪≫
    (rightDerivedLowerStarCompCoefficientSectionsIso Λ M.j).app Bη ≪≫
    (G _).mapIso ((leftDerivedUpperStarComp Λ M.ε (strictChartProjection ι f₀)).symm.app B ≪≫
      (leftDerivedUpperStarCompOfEq Λ hη).app B ≪≫
      L((d)^*⟦Λ⟧).mapIso ((leftDerivedUpperStarComp Λ b a).app B)) ≪≫
    derivedCoefficientSectionsUpperStarIsoOfIsIso Λ d _

end Langlands.Henniart.Laumon
