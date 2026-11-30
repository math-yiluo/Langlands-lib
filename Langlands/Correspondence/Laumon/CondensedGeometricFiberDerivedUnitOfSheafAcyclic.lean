import Langlands.MathlibBase
import Langlands.CategoryTheory.TriangulatedAdjunctionUnitIso
import Langlands.CategoryTheory.DerivedAdjunctionUnitSingle
import Langlands.Correspondence.Laumon.CondensedGeometricFiberSheafAcyclic
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleInduction

/-! # The derived unit of condensed geometric-fibre descent from sheaf-level acyclicity -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- `CondensedGeometricFiberSheafAcyclicStatement` implies
`CondensedGeometricFiberDerivedUnitStatement`, with the right adjoint
`geometricFiberWeilLowerStarRightAdjoint`. -/
theorem condensedGeometricFiberDerivedUnit_of_sheafAcyclic
    (h : CondensedGeometricFiberSheafAcyclicStatement.{u}) :
    CondensedGeometricFiberDerivedUnitStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _
  refine ⟨_, inferInstance,
    geometricFiberWeilLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) X.hom, fun L ↦ ?_⟩
  have hL := L.property
  refine prop_of_boundedConstructible (Adjunction.unitIsoLocus
      (geometricFiberWeilLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ)
        X.hom).mapDerivedCategoryRightDerivedAdjunction) ?_ ?_ ?_ ?_ ?_ hL
  · exact fun _ hK ↦ Adjunction.unitIsoLocus_of_isZero _ hK
  · exact fun hK e ↦ (Adjunction.unitIsoLocus _).prop_of_iso e hK
  · exact fun n hK ↦ Adjunction.unitIsoLocus_shift _ hK n
  · exact fun T hT h₁ h₃ ↦ Adjunction.unitIsoLocus_ext₂ _ T hT h₁ h₃
  · intro F hF
    have h' := h k ℓ X F hF
    exact Adjunction.unitIsoLocus_mapDerivedCategoryRightDerivedAdjunction_singleFunctor
      (geometricFiberWeilLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) X.hom) F h'.1 h'.2

end Langlands.Henniart.Laumon
