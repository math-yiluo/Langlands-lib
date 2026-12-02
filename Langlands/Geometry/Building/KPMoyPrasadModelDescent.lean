import Langlands.Geometry.Building.KPMoyPrasadUnramifiedModelProof
import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadGaloisInvariance
import Langlands.GroupScheme.IntegralModel.UnramifiedSmoothDescentProof
import Langlands.GroupScheme.IntegralModel.ConnectedFibreDescent
import Langlands.AlgebraicGeometry.GeometricallyConnectedDescent

/-! # Descent of the models `𝒢_{x,r}` to the integers of `F`

Let `F` be a nonarchimedean local field with maximal unramified extension
`K = inertiaFixedField F`. This module proves:

* `IntegralModel.hasGeometricallyConnectedFibres_of_unramified_iso`: a model `M` of `G` over
  `𝒪[F]` has geometrically connected fibres as soon as its base change to the integers of `K`
  is isomorphic, over the identity of `G_K`, to a model with geometrically connected fibres.
* `ApartmentLift.exists_minimalCongruentMoyPrasadModel`: for a special-torus apartment lift `L`
  of building data `P` of `G`, a point `y` of the apartment and a depth `r ≥ 0`, there is a
  smooth model of `G` over `𝒪[F]` with geometrically connected fibres whose integral points
  over the integers of `K` are `G(K)_{L.e y, r}`: the descent of the model of KP Theorem 8.5.2
  (Kaletha–Prasad, *Bruhat–Tits theory: a new approach* (2023)) along `K/F`, as in KP §9.8.2.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.GroupScheme.IntegralModel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}

local instance moyPrasadModelDescentIntegerAlgebra : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

/-- Geometric connectedness of the fibres descends from any model isomorphic, over the identity
of the generic group, to the base change to the integers of the maximal unramified extension:
the map `Spec 𝒪_K → Spec 𝒪[F]` is surjective. -/
theorem hasGeometricallyConnectedFibres_of_unramified_iso (M : IntegralModel ↥𝒪[F] F G)
    {N : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F)
      (baseChanged F (inertiaFixedField F) G)}
    (e : M.baseChangeUnramified.Iso N (CategoryTheory.Iso.refl _))
    (h : N.HasGeometricallyConnectedFibres) : M.HasGeometricallyConnectedFibres := by
  have : Surjective (Spec.algebraMap ↥𝒪[F] (fixedFieldIntegers F)) :=
    (valuationInteger_fpqc (ValuativeRel.valuation F) (fixedFieldValuation F)).1
  have hN : GeometricallyConnected N.group.X.hom := h
  let eX := (Over.forget _).mapIso ((Grp.forget _).mapIso e.iso)
  have hw : eX.hom ≫ N.group.X.hom = M.baseChangeUnramified.group.X.hom := Over.w _
  have hbc : GeometricallyConnected M.baseChangeUnramified.group.X.hom := by
    rw [← hw]
    exact (MorphismProperty.cancel_left_of_respectsIso @GeometricallyConnected eX.hom _).mpr hN
  have : GeometricallyConnected (CategoryTheory.Limits.pullback.snd M.group.X.hom
      (Spec.algebraMap ↥𝒪[F] (fixedFieldIntegers F))) := hbc
  exact Langlands.AlgebraicGeometry.geometricallyConnected_of_surjective_baseChange
    M.group.X.hom (Spec.algebraMap ↥𝒪[F] (fixedFieldIntegers F))

end Langlands.GroupScheme.IntegralModel

namespace Langlands.Geometry.Building

private instance moyPrasadModelDescentAffineHom {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom (baseChanged F (UnramifiedClosure F) G).X.hom := by
  change IsAffineHom
    (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap F (UnramifiedClosure F)))
  infer_instance

namespace ParahoricBuildingData.UnramifiedComparisonTorus.ApartmentLift

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {P : ParahoricBuildingData G} {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift)

/-- **Descent of `𝒢_{L.e y, r}`.** For a special-torus apartment lift `L`, a point `y` and a
depth `r`, there is a smooth model of `G` over `𝒪[F]` with geometrically connected fibres whose
integral points over the integers of `K` are `G(K)_{L.e y, r}`. -/
theorem exists_minimalCongruentMoyPrasadModel (y : P.Apartment) (r : ℝ≥0) :
    ∃ M : IntegralModel ↥𝒪[F] F G,
      M.IsSmooth ∧ M.HasGeometricallyConnectedFibres ∧
      M.baseChangeUnramified.integralPoints =
        L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e y) r := by
  obtain ⟨M', hM', hM'conn, hM'pts, -⟩ := unramifiedMoyPrasadModel F
    (baseChanged F (UnramifiedClosure F) G) L.buildingData L.centralizer_isTorus (L.e y) r
  obtain ⟨M, hM, ⟨e⟩⟩ := IntegralModel.unramifiedSmoothModelDescent F G M' hM'
    (fun σ g hg => by
      rw [hM'pts] at hg ⊢
      rw [← L.map_rationalConjugate_minimalCongruentMoyPrasad σ y r]
      exact ⟨g, hg, rfl⟩)
  exact ⟨M, hM, M.hasGeometricallyConnectedFibres_of_unramified_iso e hM'conn,
    e.integralPoints_eq.trans hM'pts⟩

end ParahoricBuildingData.UnramifiedComparisonTorus.ApartmentLift

end Langlands.Geometry.Building
