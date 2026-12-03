import Langlands.Correspondence.Laumon.FourierFiniteCycleStalks
import Langlands.Correspondence.Laumon.GeometricPointCoefficientSections
import Langlands.Correspondence.Laumon.FourierFiniteSpecialPoint

/-!
# The special stalk at a finite Fourier target

Combining the three derived pullbacks gives the coefficient stalk of the input
complex at the geometric special point of the target.
-/

noncomputable section

universe u

open CategoryTheory Limits MonObj AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

theorem finiteTargetSpecialStalk : FiniteTargetSpecialStalkStatement.{u} := by
  intro k _ _ ℓ _ _ M κ _ _ _ a z hz n
  let Λℓ := Profinite.padicAlgClRingObj.{u} ℓ
  let x := finiteFourierTargetPoint κ
  let i := (traitNearbyModel (endStrictRingHom κ) (𝟙 (Spec (.of (endRing κ))))).i
  let q := strictChartProjection (endStrictRingHom κ) (𝟙 (Spec (.of (endRing κ))))
  let b := finiteFourierTargetTrait k κ a
  let p := finiteFourierTargetSpecialPoint k a
  let e := (leftDerivedUpperStarComp Λℓ x i).symm.app _ ≪≫
    (leftDerivedUpperStarComp Λℓ (x ≫ i) q).symm.app _ ≪≫
    (leftDerivedUpperStarComp Λℓ ((x ≫ i) ≫ q) b).symm.app M.obj
  let e' := (DerivedCategory.homologyFunctor _ n).mapIso
    ((condensedRingCoefficientSections Λℓ specZ).rightDerivedFunctor.mapIso
      ((R((toSpecZ (Spec (.of (strictResidueRing κ))))_*⟦Λℓ⟧)).mapIso e))
  have hF := isField_strictResidueRing (k := κ)
  have hsep := isSepClosed_strictResidueRing (k := κ)
  obtain ⟨hFinite, hRank⟩ :=
    finite_finrank_pointSectionsCohomology_leftDerivedUpperStar ℓ hF hsep p M n
  let φ := e'.toLinearEquiv
  exact ⟨(Module.Finite.equiv_iff φ).2 hFinite,
    φ.finrank_eq.trans (hRank.trans
      (geometricStalkDimension_finiteFourierTargetSpecialPoint k ℓ a M n z hz))⟩

end Langlands.Henniart.Laumon
