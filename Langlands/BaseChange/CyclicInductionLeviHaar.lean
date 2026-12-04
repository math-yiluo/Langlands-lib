import Langlands.Analysis.Local.QuotientFinTwoHaarTransport
import Langlands.BaseChange.CyclicInductionLevi
import Langlands.BaseChange.CyclicInductionRankTransport
import Langlands.BaseChange.OrdinarySphericalTwoBlockOrbitalDescent

/-! # Common centralizer Haar measures for cyclic induction descent -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory Langlands.GeneralLinear Langlands.JacquetLanglands
open Langlands.QuotientIntegration Langlands.Unramified Langlands.RankinSelberg

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {p : ℕ} [Fact p.Prime]

local instance inductionLeviHaarGLSecondCountable (K : PadicField p) (n : ℕ) :
    SecondCountableTopology (GeneralLinear n K.Carrier) :=
  LocalFieldTopology.generalLinear_secondCountableTopology K.Carrier n

private def centralizerPiContinuousMulEquiv {A : Fin 2 → Type*} {B : Fin 2 → Type*}
    [∀ i, Group (A i)] [∀ i, Group (B i)] [∀ i, TopologicalSpace (A i)]
    [∀ i, TopologicalSpace (B i)] (e : ∀ i, A i ≃ₜ* B i) :
    (∀ i, A i) ≃ₜ* (∀ i, B i) where
  toMulEquiv := MulEquiv.piCongrRight fun i => (e i).toMulEquiv
  continuous_toFun := continuous_pi fun i => (e i).continuous.comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i => (e i).symm.continuous.comp (continuous_apply i)

variable (F : PadicField.{u} p) (E : PadicField.{v} p)
  [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
  [FiniteDimensional F.Carrier E.Carrier] {d rG rH : ℕ} {mG mH : Fin 2 → ℕ}
  (b : Module.Basis (Fin d) F.Carrier E.Carrier)
  (hG : ∑ i, (mG i + 1) = rG + 1) (hH : ∑ i, (mH i + 1) = rH + 1)

local notation "BG" => succBlockShape mG hG
local notation "BH" => succBlockShape mH hH

/-- The product centralizer Haar measure transported to the ambient field equals the
product of the two transported measures, with the same block-diagonal embeddings. -/
def CyclicInductionLeviHaarAt
    (hn : rG + 1 = (rH + 1) * d) (hBlocks : ∀ i, mG i + 1 = (mH i + 1) * d)
    (L : (BH).Levi E.Carrier) : Prop :=
  let LG := restrictionLeviComponents b hG hH hBlocks L
  let γ := (BH).leviEmbedding E.Carrier L
  ∀ (hRegB : ∀ i, IsRegularSemisimple (restrictionEmbedding b (mH i + 1) (L i)))
    (hCopH : Pairwise fun i j => IsCoprime (L i).val.charpoly (L j).val.charpoly)
    (hCopG : Pairwise fun i j => IsCoprime (LG i).val.charpoly (LG j).val.charpoly)
    (μ : ∀ i : Fin 2, Measure (glCentralizer (L i))) [∀ i, SigmaFinite (μ i)],
  let μG (i : Fin 2) := Measure.map
    (restrictionCentralizerAtRankContinuousMulEquiv F E b (hBlocks i) (L i) (hRegB i)) (μ i)
  let iG := restrictionEmbeddingAtRank b hn
  Measure.map (fun t : glCentralizer γ => iG t.val)
      (Measure.map (ordinaryLeviCentralizerEquiv E hH L hCopH)
        (finTwoSubgroupMeasure (fun i => glCentralizer (L i)) (μ 0) (μ 1))) =
    Measure.map (fun t : glCentralizer ((BG).leviEmbedding F.Carrier LG) => t.val)
      (Measure.map (ordinaryLeviCentralizerEquiv F hG LG hCopG)
        (finTwoSubgroupMeasure (fun i => glCentralizer (LG i)) (μG 0) (μG 1)))

set_option maxHeartbeats 1500000 in
theorem cyclicInductionLeviHaar
    (hn : rG + 1 = (rH + 1) * d) (hBlocks : ∀ i, mG i + 1 = (mH i + 1) * d)
    (L : (BH).Levi E.Carrier) : CyclicInductionLeviHaarAt F E b hG hH hn hBlocks L := by
  intro hRegB hCopH hCopG μ _ μG iG
  let LG := restrictionLeviComponents b hG hH hBlocks L
  let γ := (BH).leviEmbedding E.Carrier L
  let AH (i : Fin 2) := glCentralizer (L i)
  let AG (i : Fin 2) := glCentralizer (LG i)
  let q (i : Fin 2) : AH i ≃ₜ* AG i :=
    restrictionCentralizerAtRankContinuousMulEquiv F E b (hBlocks i) (L i) (hRegB i)
  let e := (piSubgroupHomeomorph AH).trans
    ((centralizerPiContinuousMulEquiv q).trans (piSubgroupHomeomorph AG).symm)
  let eH := ordinaryLeviCentralizerEquiv E hH L hCopH
  let eG := ordinaryLeviCentralizerEquiv F hG LG hCopG
  let tH (x : glCentralizer γ) := iG x.val
  let tG (x : glCentralizer ((BG).leviEmbedding F.Carrier LG)) := x.val
  have htH : Measurable tH := by
    change Measurable (fun x : glCentralizer γ =>
      (GeneralLinear.reindex (R := F.Carrier) (finCongr hn)).symm
        (restrictionEmbedding b (rH + 1) x.val))
    exact ((GeneralLinear.reindexContinuous (R := F.Carrier) (finCongr hn)).symm.continuous.comp
      ((isClosedEmbedding_padicRestrictionEmbedding F E b).continuous.comp continuous_subtype_val)).measurable
  have htG : Measurable tG := measurable_subtype_coe
  have hCoord (a : Subgroup.pi Set.univ AH) (i : Fin 2) :
      piSubgroupHomeomorph AG (e a) i = q i (piSubgroupHomeomorph AH a i) := by
    change piSubgroupHomeomorph AG ((piSubgroupHomeomorph AG).symm
      (fun i => q i (piSubgroupHomeomorph AH a i))) i = _
    rw [ContinuousMulEquiv.apply_symm_apply]
  have hFun : tH ∘ eH = tG ∘ eG ∘ e := by
    funext a
    have he (i : Fin 2) : (e a).val i = restrictionEmbeddingAtRank b (hBlocks i) (a.val i) := by
      have h := congrArg Subtype.val (hCoord a i)
      change (e a).val i = (q i (piSubgroupHomeomorph AH a i)).val at h
      rw [h]
      exact restrictionCentralizerAtRankContinuousMulEquiv_val F E b (hBlocks i) _ _ _
    change iG ((BH).leviEmbedding E.Carrier a.val) = (BG).leviEmbedding F.Carrier (e a).val
    change (GeneralLinear.reindex (R := F.Carrier) (finCongr hn)).symm
      (restrictionEmbedding b (rH + 1) ((BH).leviEmbedding E.Carrier a.val)) = _
    rw [restrictionEmbedding_leviEmbedding b hG hH hn hBlocks, MulEquiv.symm_apply_apply]
    exact congrArg ((BG).leviEmbedding F.Carrier) (funext fun i => (he i).symm)
  have hμ := map_finTwoSubgroupMeasure AH AG q e hCoord (μ 0) (μ 1)
  let ν := finTwoSubgroupMeasure AH (μ 0) (μ 1)
  exact calc Measure.map tH (Measure.map eH ν)
      = Measure.map (tH ∘ eH) ν := Measure.map_map htH eH.continuous.measurable
    _ = Measure.map (tG ∘ eG ∘ e) ν := congrArg (fun f => Measure.map f ν) hFun
    _ = Measure.map (tG ∘ eG) (Measure.map e ν) :=
        (Measure.map_map (htG.comp eG.continuous.measurable) e.continuous.measurable).symm
    _ = Measure.map (tG ∘ eG)
          (finTwoSubgroupMeasure AG (Measure.map (q 0) (μ 0)) (Measure.map (q 1) (μ 1))) :=
        congrArg (Measure.map (tG ∘ eG)) hμ
    _ = Measure.map tG (Measure.map eG
          (finTwoSubgroupMeasure AG (Measure.map (q 0) (μ 0)) (Measure.map (q 1) (μ 1)))) :=
        (Measure.map_map htG eG.continuous.measurable).symm

end Langlands.BaseChange
