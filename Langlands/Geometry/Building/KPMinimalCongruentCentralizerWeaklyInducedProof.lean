import Langlands.Geometry.Building.KPMinimalCongruentCentralizerIndependenceProof
import Langlands.Geometry.Building.TorusFiltration.WeaklyInducedProof

/-! # The weakly induced comparison for `Z(F)_r` (KP Corollary B.10.13, §9.8)

If the centralizer torus of a special-torus lift is weakly induced, the minimal congruent
and the standard torus filtrations of it agree (KP Corollary B.10.13,
`minimalCongruentWeaklyInduced`), so the minimal congruent Moy–Prasad group of the lift is
its standard Moy–Prasad group. Independence of the lift
(`minimalCongruentCentralizerIndependence`) identifies the subgroup of `Z(F)` computed from
this lift with `Z(F)_r`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

/-- For building data over `K` whose centralizer torus is weakly induced, the minimal
congruent Moy–Prasad groups are the standard ones. -/
theorem MaximalUnramified.BuildingData.minimalCongruentMoyPrasad_eq_moyPrasad_of_weaklyInduced
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))} [IsAffineHom H.X.hom]
    (B : MaximalUnramified.BuildingData F H) (hT : IsTorus B.centralizer.Z)
    (hW : IsWeaklyInducedTorus F (B.centralizerTorus hT)) (x : B.Apartment) (r : ℝ≥0) :
    B.minimalCongruentMoyPrasad hT x r = B.moyPrasad hT x r := by
  have hfilt : B.minimalCongruentTorusFiltration hT r = B.centralizerTorusFiltration hT r :=
    minimalCongruentWeaklyInduced F (B.centralizerTorus hT) hT hW r
  change B.moyPrasadWith (B.minimalCongruentTorusFiltration hT) x r =
    B.moyPrasadWith (B.centralizerTorusFiltration hT) x r
  unfold MaximalUnramified.BuildingData.moyPrasadWith
  rw [hfilt]

/-- **Weakly induced comparison** (KP Corollary B.10.13 and §9.8): if the centralizer torus
of a special-torus lift is weakly induced, `Z(F)_r` is the preimage in `Z(F)` of the standard
Moy–Prasad group `Z(K)_{x,r}` of that lift. -/
theorem minimalCongruentCentralizerWeaklyInduced :
    MinimalCongruentCentralizerWeaklyInducedStatement.{u} := by
  intro F _ _ _ _ G _ P t L hW r
  rw [← minimalCongruentCentralizerIndependence F G P t L r]
  unfold ParahoricBuildingData.minimalCongruentCentralizerPointsOfLift
  rw [L.buildingData.minimalCongruentMoyPrasad_eq_moyPrasad_of_weaklyInduced
    L.centralizer_isTorus hW]

end Langlands.Geometry.Building
