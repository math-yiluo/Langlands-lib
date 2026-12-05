import Langlands.Correspondence.Laumon.UnramifiedStrictLineCoherence
import Langlands.Correspondence.Laumon.EndTraitBoundary
import Langlands.Correspondence.Laumon.VanishingCyclesMapsReduction
import Langlands.AlgebraicGeometry.ProEtaleLisseCohomologyDualizable

/-!
# The unramified line on the strict charts from the line on points

This module proves `Langlands.Henniart.Laumon.UnramifiedStrictLineReductionStatement`: the
geometric triviality of the unramified line (`UnramifiedLineGeometricTrivialStatement`), its
residue scalar (`UnramifiedLineResidueScalarStatement`) and the degree-zero test for
endomorphisms of the unit at a point (`PointUnitScalarStatement`) imply
`UnramifiedStrictLineStatement`.

* Dualizability holds because the unramified line is a lisse sheaf, hence locally free.
* The strict chart maps to `Spec k` through `Spec` of the algebraically closed constant field
  `endConstants k`, so the pullback of the line to the chart is the pullback of its trivial
  pullback to `Spec (endConstants k)`.
* At the lift `x` of a rational point, `specialBaseLineActionScalar` is unfolded and its pullback
  comparison and composition isomorphism are replaced by variables (`generalize_app`); the
  computation over variable schemes `homology_point_descent_eq_smul` then identifies its action
  on stalk cohomology with the residue scalar `χ(σ')`.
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

namespace UnramifiedStrictLine

/-- The lift `x` of a rational point `x₀` to the special fibre of the strict chart, followed by
the special fibre inclusion, the chart projection and the base map `X ⟶ Spec k`, is the map
`Spec k̄ ⟶ Spec k` of the strict residue field. -/
theorem rationalStrictChartPoint_base {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of (endRing k))) (x₀ : Spec (.of k) ⟶ X)
    (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k))) :
    (rationalStrictChartPoint x₀ hx₀ ≫ ((traitNearbyModel (endStrictRingHom k) f).i ≫
        strictChartProjection (endStrictRingHom k) f)) ≫ (f ≫ endTraitBase k) =
      Spec.map (CommRingCat.ofHom (strictResidueBaseHom k)) :=
  (congrArg (· ≫ (f ≫ endTraitBase k)) (rationalStrictChartPoint_i_projection k x₀ hx₀)).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (Spec.map (CommRingCat.ofHom (strictResidueBaseHom k)) ≫ ·)
        ((Category.assoc x₀ f _).symm.trans
          ((congrArg (· ≫ endTraitBase k) hx₀).trans (endClosedPoint_base k)))).trans
        (Category.comp_id _)))

end UnramifiedStrictLine

open UnramifiedStrictLine in
set_option maxHeartbeats 400000 in
attribute [local instance] Langlands.LocalField.Laurent.valuativeRel in
/-- **The unramified line on the strict charts from the line on points.** Geometric triviality,
the residue scalar of the unramified line and the degree-zero test for endomorphisms of the unit
at a point imply `UnramifiedStrictLineStatement`. -/
theorem unramifiedStrictLineReduction : UnramifiedStrictLineReductionStatement.{u} := by
  intro hTriv hRes hUnit k _ _ ℓ _ χ
  refine ⟨?_, fun X f => ⟨?_, fun x₀ hx₀ t σ' C n => ?_⟩⟩
  · exact Langlands.ProEtale.isDualizable_singleFunctor_obj_of_isLocallyFree ℓ 0 _
      (IsAdicLisseSheaf.isLocallyFree (H := (unramifiedLine k ℓ χ).obj)
        (unramifiedLine k ℓ χ).property)
  · have := isAlgClosed_endConstants k
    obtain ⟨TΩ⟩ := hTriv k ℓ χ (endConstants k) (endConstantsHom k)
    have hring : Spec.map (CommRingCat.ofHom (endStrictRingHom k)) ≫ endTraitBase k =
        Spec.map (CommRingCat.ofHom (strictConstantsHom k)) ≫
          Spec.map (CommRingCat.ofHom (endConstantsHom k)) := by
      rw [endTraitBase, ← Spec.map_comp, ← Spec.map_comp]
      congr 1
    have hcomp : strictChartProjection (endStrictRingHom k) f ≫ (f ≫ endTraitBase k) =
        (strictChartStructure (endStrictRingHom k) f ≫
          Spec.map (CommRingCat.ofHom (strictConstantsHom k))) ≫
            Spec.map (CommRingCat.ofHom (endConstantsHom k)) := by
      rw [← Category.assoc, pullback.condition, Category.assoc, hring, Category.assoc]
    exact nonempty_iso_unit L((f ≫ endTraitBase k)^*⟦Profinite.padicAlgClRingObj ℓ⟧)
      L((strictChartProjection (endStrictRingHom k) f)^*⟦Profinite.padicAlgClRingObj ℓ⟧)
      L((Spec.map (CommRingCat.ofHom (endConstantsHom k)))^*⟦Profinite.padicAlgClRingObj ℓ⟧)
      L((strictChartStructure (endStrictRingHom k) f ≫
        Spec.map (CommRingCat.ofHom (strictConstantsHom k)))^*⟦Profinite.padicAlgClRingObj ℓ⟧)
      _ (leftDerivedUpperStarCompOfEq (Profinite.padicAlgClRingObj ℓ) hcomp)
      (leftDerivedUpperStarCompOfEq (Profinite.padicAlgClRingObj ℓ) rfl)
      (unramifiedLineComplex ℓ χ) TΩ
  · delta specialBaseLineActionScalar specialFibreAction
    generalize_app leftDerivedUpperStarCompOfEq => cg hcg
    generalize_app pullbackSquareComparison => ψi hψi
    exact homology_point_descent_eq_smul (Profinite.padicAlgClRingObj ℓ) _ _
      ⟨rationalStrictChartPoint_galois x₀ hx₀ (completionRestriction k σ')⟩
      (rationalStrictChartPoint_base f x₀ hx₀)
      (strictResidueGalois_spec_comp_baseHom (completionRestriction k σ'))
      (unramifiedLineComplex ℓ χ) t ψi hψi cg hcg _ hUnit (hRes k ℓ χ σ') C n

end Langlands.Henniart.Laumon
