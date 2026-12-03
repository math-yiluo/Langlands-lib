import Langlands.BruhatTits.IntegralModels.MinimalCongruentDepthZeroRadical
import Langlands.BruhatTits.IntegralModels.UnramifiedQuotientBaseChange
import Langlands.Geometry.Building.KPMoyPrasadLieLattices
import Langlands.Geometry.Building.TorusFiltration.CongruenceProof

/-! # The strict positive group as the preimage of the unipotent radical -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building.ParahoricBuildingData

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
  (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder)
  (x : P.Apartment) (D : RelativeComponentModelData ↥𝒪[F] F G)
  (hD : D.neutral = P.moyPrasadModel hG hP h x 0)
  (Q : SpecialFibreQuotientData D) (hQ : Q.IsReductiveQuotient)

private instance : IsAffineHom (baseChanged F (inertiaFixedField F) G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom
    (baseMap F (inertiaFixedField F)))
  infer_instance

private theorem mem_iSup_positive {A : Type*} [Group A] {J : ℝ≥0 → Subgroup A}
    (hJ : Antitone J) {g : A} :
    g ∈ (⨆ (s : ℝ≥0) (_ : 0 < s), J s) ↔ ∃ s : ℝ≥0, 0 < s ∧ g ∈ J s := by
  have : Nonempty {s : ℝ≥0 // 0 < s} := ⟨⟨1, zero_lt_one⟩⟩
  rw [iSup_subtype', Subgroup.mem_iSup_of_directed]
  · exact ⟨fun ⟨s, hs⟩ => ⟨s.1, s.2, hs⟩, fun ⟨s, hs, hg⟩ => ⟨⟨s, hs⟩, hg⟩⟩
  · intro s t
    exact ⟨⟨min s.1 t.1, lt_min s.2 t.2⟩, hJ (min_le_left _ _), hJ (min_le_right _ _)⟩

include hD hQ

set_option maxHeartbeats 1600000 in
/-- Over the maximal unramified integers, the preimage of the radical of the depth-zero
special fibre has generic-point image the strict positive Moy–Prasad group. -/
theorem unramifiedPositivePoints_eq_moyPrasadPlus :
    Q.unramifiedBaseChange.positivePoints =
      P.unramifiedApartmentLift.2.buildingData.minimalCongruentMoyPrasadPlus
        P.unramifiedApartmentLift.2.centralizer_isTorus (P.unramifiedApartmentLift.2.e x) 0 := by
  let L := P.unramifiedApartmentLift.2
  have hpts : D.neutral.baseChangeUnramified.integralPoints =
      L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x) 0 := by
    rw [hD, P.moyPrasadModel_unramifiedIntegralPoints hG hP h x 0]
  have hQB := Q.isReductiveQuotient_unramifiedBaseChange hQ
  let : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
    Valuation.HasExtension.instAlgebraInteger
      (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)
  let : IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
    Valuation.HasExtension.instIsScalarTowerInteger
      (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)
  have hSmooth : D.neutral.baseChangeUnramified.IsSmooth :=
    D.neutral.isSmooth_baseChange (fixedFieldIntegers F) (inertiaFixedField F) D.neutral_smooth
  exact radicalPreimage_eq_minimalCongruentMoyPrasadPlus_zero L.buildingData
    L.centralizer_isTorus (L.e x) D.neutral.baseChangeUnramified hSmooth hpts
    Q.unramifiedBaseChange.radicalInclusion hQB.1

/-- Each positive point over the maximal unramified field comes from an integral section
of a model of strictly positive depth. -/
theorem exists_pos_depth_of_unramifiedPositivePoint
    {g : rationalPoints (baseChanged F (inertiaFixedField F) G)}
    (hg : g ∈ Q.unramifiedBaseChange.positivePoints) :
    ∃ t : ℝ≥0, 0 < t ∧
      g ∈ (P.moyPrasadModel hG hP h x t).baseChangeUnramified.integralPoints := by
  let L := P.unramifiedApartmentLift.2
  have hmono : Antitone (L.buildingData.minimalCongruentMoyPrasad
      L.centralizer_isTorus (L.e x)) :=
    L.buildingData.moyPrasadWith_antitone
      (minimalCongruentPoints_antitone F (L.buildingData.centralizerTorus L.centralizer_isTorus)
        L.centralizer_isTorus) (L.e x)
  rw [P.unramifiedPositivePoints_eq_moyPrasadPlus hG hP h x D hD Q hQ] at hg
  obtain ⟨t, ht, hgt⟩ := (mem_iSup_positive hmono).mp hg
  exact ⟨t, ht, (P.moyPrasadModel_unramifiedIntegralPoints hG hP h x t).symm ▸ hgt⟩

set_option maxHeartbeats 1600000 in
/-- **KP 13.2.6.** The positive subgroup of a supplied reductive quotient of the depth-zero
model is the strict positive Moy–Prasad group. -/
theorem positivePoints_eq_minimalCongruentMoyPrasadPlus :
    Q.positivePoints = P.minimalCongruentMoyPrasadPlus h x 0 := by
  let L := P.unramifiedApartmentLift.2
  have hmono : Antitone (L.buildingData.minimalCongruentMoyPrasad
      L.centralizer_isTorus (L.e x)) :=
    L.buildingData.moyPrasadWith_antitone
      (minimalCongruentPoints_antitone F (L.buildingData.centralizerTorus L.centralizer_isTorus)
        L.centralizer_isTorus) (L.e x)
  have hmono' : Antitone (P.minimalCongruentMoyPrasad h x) :=
    (P.minimalCongruentCentralizerFiltration h).moyPrasad_antitone x
  ext g
  rw [Q.mem_positivePoints_iff_unramifiedBaseChange hQ,
    P.unramifiedPositivePoints_eq_moyPrasadPlus hG hP h x D hD Q hQ]
  change _ ∈ (⨆ (s : ℝ≥0) (_ : 0 < s),
      L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x) s) ↔
    g ∈ (⨆ (s : ℝ≥0) (_ : 0 < s), P.minimalCongruentMoyPrasad h x s)
  rw [mem_iSup_positive hmono, mem_iSup_positive hmono']
  have hdepth (s : ℝ≥0) :
      rationalExtend F (inertiaFixedField F) G g ∈
          L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x) s ↔
        g ∈ P.minimalCongruentMoyPrasad h x s := by
    rw [← P.moyPrasadModel_unramifiedIntegralPoints hG hP h x s,
      IntegralModel.mem_integralPoints_rationalExtend_iff_unramified,
      P.moyPrasadModel_integralPoints hG hP h x s]
  exact exists_congr fun s => and_congr_right fun _ => hdepth s

end Langlands.Geometry.Building.ParahoricBuildingData
