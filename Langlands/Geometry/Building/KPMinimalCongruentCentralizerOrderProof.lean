import Langlands.Geometry.Building.KPMinimalCongruentCentralizerStatements
import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadProduct
import Langlands.Geometry.Building.KPLocalMoyPrasadIntersectionLevi
import Langlands.Geometry.Building.TorusFiltration.OrderProof

/-! # Order properties of the minimal congruent centralizer filtration -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj NNReal Pointwise
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Geometry.Building

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))} [IsAffineHom H.X.hom]
  (B : BuildingData F H) (hT : IsTorus B.centralizer.Z)

/-- The minimal congruent torus filtration is separated. -/
theorem iInf_minimalCongruentTorusFiltration_eq_bot :
    ⨅ r : ℝ≥0, B.minimalCongruentTorusFiltration hT r = ⊥ :=
  (minimalCongruentOrder F (B.centralizerTorus hT) hT).2.1

/-- **Separation of the minimal congruent groups.** `⋂_r G(K)ᵐᶜ_{x,r} = {1}`, from the
positive-depth sign product, uniqueness in the open cell, and the separation of the root
filtrations and of the minimal congruent torus filtration. -/
theorem iInf_minimalCongruentMoyPrasad_eq_bot (x : B.Apartment) :
    ⨅ r : ℝ≥0, B.minimalCongruentMoyPrasad hT x r = ⊥ := by
  obtain ⟨mu, hmu⟩ := B.exists_genericCocharacter
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_iInf] at hg
  rw [Subgroup.mem_bot]
  have hcover : ∀ r : ℝ≥0, 0 < r →
      ∃ u ∈ B.rootFiltrationSpan x (positiveRelativeRoots B.i (-mu)) r,
        ∃ z ∈ B.minimalCongruentTorusFiltration hT r,
          ∃ v ∈ B.rootFiltrationSpan x (positiveRelativeRoots B.i mu) r,
            g = u * rationalPoints.map B.centralizer.j z * v := by
    intro r hr
    have hg' : g ∈ (B.minimalCongruentMoyPrasad hT x r : Set (rationalPoints H)) := hg r
    rw [B.minimalCongruentMoyPrasad_eq_negative_image_positive hT x r hr mu hmu] at hg'
    obtain ⟨_, ⟨u, hu, w, hw, rfl⟩, v, hv, rfl⟩ := hg'
    obtain ⟨z, hz, rfl⟩ := hw
    exact ⟨u, hu, z, hz, v, hv, rfl⟩
  choose u hu z hz v hv huv using hcover
  have hsame (r : ℝ≥0) (hr : 0 < r) :
      u r hr = u 1 one_pos ∧ z r hr = z 1 one_pos ∧ v r hr = v 1 one_pos :=
    B.eq_of_mul_eq_mul mu
      (B.rootFiltrationSpan_le_rootGroupSpan x _ r (hu r hr))
      (B.rootFiltrationSpan_le_rootGroupSpan x _ 1 (hu 1 one_pos))
      (B.rootFiltrationSpan_le_rootGroupSpan x _ r (hv r hr))
      (B.rootFiltrationSpan_le_rootGroupSpan x _ 1 (hv 1 one_pos))
      ((huv r hr).symm.trans (huv 1 one_pos))
  have hu1 : u 1 one_pos = 1 := by
    apply B.eq_one_of_forall_mem_rootFiltrationSpan x (-mu)
    intro r hr
    rw [← (hsame r hr).1]
    exact hu r hr
  have hv1 : v 1 one_pos = 1 := by
    apply B.eq_one_of_forall_mem_rootFiltrationSpan x mu
    intro r hr
    rw [← (hsame r hr).2.2]
    exact hv r hr
  have hz1 : z 1 one_pos = 1 := by
    have hmem : z 1 one_pos ∈ ⨅ r : ℝ≥0, B.minimalCongruentTorusFiltration hT r := by
      rw [Subgroup.mem_iInf]
      intro r
      rcases (show (0 : ℝ≥0) ≤ r from zero_le).eq_or_lt with h0 | hr
      · rw [← h0]
        exact B.minimalCongruentTorusFiltration_antitone hT
          (show (0 : ℝ≥0) ≤ 1 from zero_le) (hz 1 one_pos)
      · rw [← (hsame r hr).2.1]
        exact hz r hr
    rw [B.iInf_minimalCongruentTorusFiltration_eq_bot hT] at hmem
    exact hmem
  rw [huv 1 one_pos, hu1, hv1, hz1, map_one, one_mul, mul_one]

end MaximalUnramified.BuildingData

namespace ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G)

attribute [local instance] ParahoricBuildingData.centralizerAffineHom

private instance minimalCongruentExtendedAffineHom
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom (baseChanged F (UnramifiedClosure F) M).X.hom := by
  change IsAffineHom
    (CategoryTheory.Limits.pullback.snd M.X.hom (baseMap F (UnramifiedClosure F)))
  infer_instance

/-- The groups computed from any special-torus lift decrease with the depth. -/
theorem minimalCongruentCentralizerPointsOfLift_antitone
    {t : P.centralizerParahoricBuilding.UnramifiedComparisonTorus} (L : t.ApartmentLift) :
    Antitone (P.minimalCongruentCentralizerPointsOfLift L) := by
  intro r s h
  have hle : L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus
      (L.e P.centralizerBuildingPoint) s ≤
      L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus
        (L.e P.centralizerBuildingPoint) r :=
    L.buildingData.moyPrasadWith_antitone
      (L.buildingData.minimalCongruentTorusFiltration_antitone L.centralizer_isTorus) _ h
  exact Subgroup.comap_mono hle

/-- The groups computed from any special-torus lift are separated. -/
theorem iInf_minimalCongruentCentralizerPointsOfLift
    {t : P.centralizerParahoricBuilding.UnramifiedComparisonTorus} (L : t.ApartmentLift) :
    ⨅ r : ℝ≥0, P.minimalCongruentCentralizerPointsOfLift L r = ⊥ := by
  let : IsAffine P.centralizer.Z.X.left := isAffine_of_isAffineHom P.centralizer.Z.X.hom
  rw [eq_bot_iff]
  intro z hz
  have hz' : rationalExtend F (UnramifiedClosure F) P.centralizer.Z z ∈
      ⨅ r : ℝ≥0, L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus
        (L.e P.centralizerBuildingPoint) r :=
    Subgroup.mem_iInf.2 fun r => Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 hz r)
  rw [L.buildingData.iInf_minimalCongruentMoyPrasad_eq_bot, Subgroup.mem_bot] at hz'
  rw [Subgroup.mem_bot]
  apply rationalExtend_injective_of_isAffine F (UnramifiedClosure F) P.centralizer.Z
  rw [hz', map_one]

end ParahoricBuildingData

/-- The order properties of the constructed §9.8 subgroups: they decrease with the depth
and are separated. -/
theorem minimalCongruentCentralizerOrder : MinimalCongruentCentralizerOrderStatement.{u} := by
  intro F _ _ _ _ G _ P
  exact ⟨P.minimalCongruentCentralizerPointsOfLift_antitone _,
    P.iInf_minimalCongruentCentralizerPointsOfLift _⟩

end Langlands.Geometry.Building
