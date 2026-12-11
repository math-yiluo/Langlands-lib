import Langlands.Analysis.Local.QuotientInvariantComparison
import Langlands.Shimura.PEL.HarrisShelstadRankOneOrbitQuotient

/-! # The discriminant fiber measure on the rank-one quotient -/

noncomputable section

open Langlands.QuotientIntegration MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

local notation "V" => ℝ × ℂ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "U" r => ↥(signatureUnitary 2 r)

variable {r : ℕ} {p : V} (hc : IsClosed (rankOneOrbit r p))

local notation "Q" => LeftQuotient (rankOneCentralizer r p)

/-- Inverse conjugation from the left quotient to the ambient discriminant coordinates. -/
def rankOneOrbitMap (q : Q) : V :=
  (rankOneOrbitQuotient r p hc q : V)

theorem isClosedEmbedding_rankOneOrbitMap :
    Topology.IsClosedEmbedding (rankOneOrbitMap hc) :=
  hc.isClosedEmbedding_subtypeVal.comp (rankOneOrbitQuotient r p hc).isClosedEmbedding

@[simp] theorem range_rankOneOrbitMap : range (rankOneOrbitMap hc) = rankOneOrbit r p := by
  change range (Subtype.val ∘ rankOneOrbitQuotient r p hc) = rankOneOrbit r p
  rw [(rankOneOrbitQuotient r p hc).surjective.range_comp, Subtype.range_coe]

theorem rankOneOrbitMap_rightTranslate (g : U r) (q : Q) :
    rankOneOrbitMap hc (rightTranslate (rankOneCentralizer r p) g q) =
      rankOneAdjointEquiv g⁻¹ (rankOneOrbitMap hc q) := by
  induction q using Quotient.inductionOn with
  | h k =>
    change rankOneAdjointEquiv (k * g)⁻¹ p =
      rankOneAdjointEquiv g⁻¹ (rankOneAdjointEquiv k⁻¹ p)
    apply rankOneSignatureMatrix_injective r
    simp only [rankOneSignatureMatrix_adjointEquiv, _root_.mul_inv_rev, Subgroup.coe_mul,
      Subgroup.coe_inv, Units.val_mul, inv_inv, mul_assoc]

variable [MeasurableSpace (LeftQuotient (rankOneCentralizer r p))]
  [BorelSpace (LeftQuotient (rankOneCentralizer r p))]

theorem measurableEmbedding_rankOneOrbitMap : MeasurableEmbedding (rankOneOrbitMap hc) :=
  (isClosedEmbedding_rankOneOrbitMap hc).measurableEmbedding

local notation "μ" => rankOneFiberMeasure (rankOneSignatureSign r)
  (rankOneQuadraticForm (rankOneSignatureSign r) p)

/-- Pull back the ambient fiber measure along the embedding of the closed orbit quotient. -/
def rankOneQuotientFiberMeasure : Measure Q := Measure.comap (rankOneOrbitMap hc) μ

theorem rankOneQuotientFiberMeasure_apply (S : Set Q) :
    rankOneQuotientFiberMeasure hc S = μ (rankOneOrbitMap hc '' S) :=
  (measurableEmbedding_rankOneOrbitMap hc).comap_apply _ _

@[simp] theorem rankOneQuotientFiberMeasure_univ :
    rankOneQuotientFiberMeasure hc univ = μ (rankOneOrbit r p) := by
  rw [rankOneQuotientFiberMeasure_apply, image_univ, range_rankOneOrbitMap]

theorem map_rankOneQuotientFiberMeasure :
    Measure.map (rankOneOrbitMap hc) (rankOneQuotientFiberMeasure hc) =
      Measure.restrict μ (rankOneOrbit r p) := by
  rw [rankOneQuotientFiberMeasure, (measurableEmbedding_rankOneOrbitMap hc).map_comap,
    range_rankOneOrbitMap]

instance rankOneQuotientFiberMeasure_regular : (rankOneQuotientFiberMeasure hc).Regular := by
  let e := isClosedEmbedding_rankOneOrbitMap hc
  let : TopologicalSpace.MetrizableSpace Q := e.isEmbedding.metrizableSpace
  let : LocallyCompactSpace Q := e.locallyCompactSpace
  let : SigmaCompactSpace Q := e.sigmaCompactSpace
  have : IsFiniteMeasureOnCompacts (rankOneQuotientFiberMeasure hc) :=
    IsFiniteMeasureOnCompacts.comap' μ e.continuous (measurableEmbedding_rankOneOrbitMap hc)
  infer_instance

/-- Regularity, invariance, and the criterion for nonzero mass on a closed rank-one orbit. -/
def HarrisShelstadRankOneQuotientFiberStatement : Prop :=
  have := ‹BorelSpace (LeftQuotient (rankOneCentralizer r p))›;
  (rankOneQuotientFiberMeasure hc).Regular ∧
  (∀ g : U r, MeasurePreserving (rightTranslate (rankOneCentralizer r p) g)
    (rankOneQuotientFiberMeasure hc) (rankOneQuotientFiberMeasure hc)) ∧
  (rankOneQuotientFiberMeasure hc ≠ 0 ↔ μ (rankOneOrbit r p) ≠ 0)

theorem harrisShelstadRankOneQuotientFiber : HarrisShelstadRankOneQuotientFiberStatement hc := by
  refine ⟨inferInstance, fun g => ?_, ?_⟩
  · let T := rightTranslate (rankOneCentralizer r p) g
    let L := rankOneAdjointEquiv g⁻¹
    have hT : MeasurableEmbedding (T : Q → Q) := T.toMeasurableEquiv.measurableEmbedding
    refine ⟨hT.measurable, ?_⟩
    ext S hS
    change (Measure.map T (rankOneQuotientFiberMeasure hc)) S = rankOneQuotientFiberMeasure hc S
    rw [hT.map_apply, rankOneQuotientFiberMeasure_apply, rankOneQuotientFiberMeasure_apply]
    have hpre :
        rankOneOrbitMap hc '' (T ⁻¹' S) = L ⁻¹' (rankOneOrbitMap hc '' S) := by
      ext v
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨T q, hq, rankOneOrbitMap_rightTranslate hc g q⟩
      · rintro ⟨q, hq, heq⟩
        refine ⟨T.symm q, ?_, L.injective ?_⟩
        · change T (T.symm q) ∈ S
          simpa only [T.apply_symm_apply] using hq
        · rw [← rankOneOrbitMap_rightTranslate hc g (T.symm q), T.apply_symm_apply]
          exact heq
    rw [hpre]
    exact ((harrisShelstadRankOneAdjointMeasure r g⁻¹).2 _).measure_preimage
      ((measurableEmbedding_rankOneOrbitMap hc).measurableSet_image' hS).nullMeasurableSet
  · have hzero : rankOneQuotientFiberMeasure hc univ = 0 ↔
        rankOneQuotientFiberMeasure hc = 0 := measure_univ_eq_zero
    rw [rankOneQuotientFiberMeasure_univ] at hzero
    exact not_congr hzero.symm

/-- Any nonzero regular right-invariant quotient measure is a positive multiple of
the pulled-back fiber measure when the orbit has nonzero fiber mass. -/
theorem exists_pos_smul_eq_rankOneQuotientFiberMeasure
    [MeasurableSpace (U r)] [BorelSpace (U r)]
    [MeasurableSpace (rankOneCentralizer r p)] [BorelSpace (rankOneCentralizer r p)]
    (μH : Measure (rankOneCentralizer r p)) [μH.IsHaarMeasure] [μH.Regular]
    [μH.IsMulRightInvariant] (ν : Measure Q) [ν.Regular]
    (hν : ν ≠ 0) (hinv : ∀ g : U r, MeasurePreserving (rightTranslate (rankOneCentralizer r p) g) ν ν)
    (hmass : μ (rankOneOrbit r p) ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ν = ENNReal.ofReal C • rankOneQuotientFiberMeasure hc := by
  let : ProperSpace Mat := FiniteDimensional.proper ℝ Mat
  let : LocallyCompactSpace Mat := locallyCompact_of_proper
  let : LocallyCompactSpace (U r) := (isClosed_signatureUnitary_two r).locallyCompactSpace
  have h := harrisShelstadRankOneQuotientFiber hc
  exact exists_pos_smul_eq_of_rightInvariant_quotient (rankOneCentralizer r p)
    (isClosed_rankOneCentralizer r p) μH ν (rankOneQuotientFiberMeasure hc) hν
    (h.2.2.mpr hmass) hinv h.2.1

end Langlands.Shimura.KottwitzReal
