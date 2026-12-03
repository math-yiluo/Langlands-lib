import Langlands.Sheaf.Equivariant.CompletedGaloisModuleComparison.Statement
import Langlands.Sheaf.Equivariant.SemilinearEtaleToposComparison.Statement
import Langlands.Sheaf.Equivariant.SemilinearQuasiEtaleToposComparison.Statement

/-! # Completed Galois descent to smooth semilinear sheaves -/

noncomputable section

open CategoryTheory
open Langlands.Analytic.SaturatedAtlasPresentation
  (GroundFieldExtensionEtaleStatement QuasiEtaleCompStatement)
open Langlands.Sheaf (HasImagePullbacks)
open Langlands.Sheaf.Equivariant.Analytic (OpenQuotientsSmall)

set_option autoImplicit false
set_option quotPrecheck false

universe u v w

namespace Langlands.Analytic.SpaceOverField

open CompleteUltrametricField

variable (p : ℕ) [Fact p.Prime] (F : Type u)
  [NormedField F] [NormedAlgebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F]
  [IsUltrametricDist F] [CompleteSpace F]
  (hE : GroundFieldExtensionEtaleStatement.{u, u, max u v})
  (X : (fixedFieldHausdorffProperty.{u, v} (of F)).FullSubcategory)
  (R : Type (max (u + 1) (v + 1) w)) [CommRing R]

local notation "Y" => (completedGaloisSemilinearExtension p F).obj X

/-- Completed scalar extension followed by the smooth inverse image gives
equivalences with the smooth semilinear module-sheaf categories in both
topologies. The witnesses supply the smooth inverse-image functors. -/
def CompletedGaloisSmoothModuleComparisonStatement : Prop :=
  (∃ h : SemilinearEtaleInverseImageSmooth.{u, v, u, w} Y R,
    ((completedGaloisEtaleEquivariantInverseImage.{u, v, w} p F hE X R) ⋙
      semilinearEtaleSmoothInverseImage.{u, v, u, w} Y R h).IsEquivalence) ∧
  (∃ h : SemilinearQuasiEtaleInverseImageDiscrete.{u, v, u, w} Y R,
    ((completedGaloisQuasiEtaleModuleInverseImage.{u, v, w} p F hE X R) ⋙
      semilinearQuasiEtaleDiscreteInverseImage.{u, v, u, w} Y R h).IsEquivalence)

/-- Compose the module form of Example 1.2.1(ii) with both cases of
Theorem 1.4.2. The Krull group and its open-subgroup quotients fit in the
atlas universe. -/
theorem completedGaloisSmoothModuleComparison_of_comparisons
    (hXe : HasImagePullbacks (SemilinearGSpace.forgetOver varyingFieldEtale Y))
    (hXq : HasImagePullbacks (SemilinearGSpace.forgetOver varyingFieldQuasiEtale Y))
    (hcomp : QuasiEtaleCompStatement.{u, max u v} (Y).obj.V.field.carrier)
    (hmodule : CompletedGaloisModuleToposComparisonStatement.{u, v, w} p F hE X R)
    (het : SemilinearEtaleGSheafToposComparisonStatement.{u, v, u, w} Y R hXe)
    (hqe : SemilinearQuasiEtaleGSheafToposComparisonStatement.{u, v, u, w} Y R hXq) :
    CompletedGaloisSmoothModuleComparisonStatement.{u, v, w} p F hE X R := by
  have hG : OpenQuotientsSmall.{max u v, u} (G := Field.absoluteGaloisGroup F) :=
    fun _ => small_lift.{u, v, u} _
  obtain ⟨he, hq⟩ := hmodule
  constructor
  · obtain ⟨h, hunit, hcounit⟩ :=
      semilinearEtaleGSheafToposComparison_of_comp Y R hXe het hE hcomp hG
    let adj := semilinearEtaleSmoothInverseImageAdjunction.{u, v, u, w} Y R hXe h
    let : IsIso adj.unit := hunit
    let : IsIso adj.counit := hcounit
    let : (completedGaloisEtaleEquivariantInverseImage.{u, v, w} p F hE X R).IsEquivalence := he
    exact ⟨h, ((completedGaloisEtaleEquivariantInverseImage.{u, v, w} p F hE X R).asEquivalence.trans
      adj.toEquivalence).isEquivalence_functor⟩
  · obtain ⟨h, hunit, hcounit⟩ := hqe hG
    let adj := semilinearQuasiEtaleDiscreteInverseImageAdjunction.{u, v, u, w} Y R hXq h
    let : IsIso adj.unit := hunit
    let : IsIso adj.counit := hcounit
    let : (completedGaloisQuasiEtaleModuleInverseImage.{u, v, w} p F hE X R).IsEquivalence := hq
    exact ⟨h, ((completedGaloisQuasiEtaleModuleInverseImage.{u, v, w} p F hE X R).asEquivalence.trans
      adj.toEquivalence).isEquivalence_functor⟩

end Langlands.Analytic.SpaceOverField
