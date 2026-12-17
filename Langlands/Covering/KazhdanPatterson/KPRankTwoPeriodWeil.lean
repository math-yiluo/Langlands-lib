import Langlands.Covering.KazhdanPatterson.KPRankTwoPeriodAverage
import Langlands.Covering.KazhdanPatterson.KPTraceLinearSplitIntegral
import Langlands.Covering.KazhdanPatterson.KPTraceLinearMeasure
import Langlands.Analysis.Local.QuotientTranslation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported NNReal

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula
  GeneralLinearGroupPoints Langlands.QuotientIntegration JacquetLanglands

variable {F : Type} [Field F] [NumberField F] {r : ℕ}
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin (r+1)) (CommRingCat.of F)
local notation "hGL" => isConnectedReductive_generalLinear F (Fin (r+1))
private local instance : IsAffine (G).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin (r+1)) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin (r+1)) _
local notation "Γ" => canonicalRationalSubgroup F G
local notation "H" => AdelicGroupPoints F G
local notation "δ" => canonicalSubgroupHaarMeasure F G centralSplitTorusCharacter hGL
local notation "N" => AdelicGL.determinantNormOne F (r+1)
local notation "Δ" => adelicDeterminantNormOneRational F (r+1)
local notation "p" => normOneAdelicHomeomorph F (r+1)
local notation "e" => adelicHomeomorph F (r+1)
local notation "E" => kpTraceLinearQuotientHomeomorph F r
local notation "Q" => canonicalNormOneQuotientHomeomorph F G hGL
local notation "ν" => Measure.map E (normOneRationalQuotientHaarMeasure F G)
local notation "δ₀" => Measure.map p (Measure.haar : Measure (normOneSubgroup F G))
local notation "hn" => Nat.succ_ne_zero r

variable (F r) in
/-- The change of variables on quotient points for canonical periods. -/
def periodQuotientHomeomorph : LeftQuotient Δ ≃ₜ CanonicalQuotient F G :=
  (E).symm.trans (Q)

local notation "j" => periodQuotientHomeomorph F r

theorem periodQuotientHomeomorph_mk (y : N) :
    j (Quotient.mk (QuotientGroup.rightRel Δ) y) = LeftCosetSpace.mk Γ ((e).symm y.val) := by
  obtain ⟨x,rfl⟩ := (p).surjective y
  change Q ((E).symm (E (LeftCosetSpace.mk (rationalNormOneSubgroup F G) x))) =
    LeftCosetSpace.mk Γ ((e).symm (e x.val))
  rw [Homeomorph.symm_apply_apply, coe_canonicalNormOneQuotientHomeomorph,
    normOneToQuotient_mk, ContinuousMulEquiv.symm_apply_apply]

private local instance : MeasurableSpace (LeftQuotient Δ) := borel _
private local instance : BorelSpace (LeftQuotient Δ) := ⟨rfl⟩
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
private local instance : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
private local instance : LocallyCompactSpace ℝ≥0ˣ := by
  let : LocallyCompactSpace {a : ℝ // 0 < a} := (isOpen_Ioi (a := (0 : ℝ))).locallyCompactSpace
  exact (Nonneg.unitsHomeomorphPos ℝ).isOpenEmbedding.locallyCompactSpace

variable [MeasurableSpace (AdelicGL.determinantNormOne F (r+1))]
  [BorelSpace (AdelicGL.determinantNormOne F (r+1))]
  (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]

/-- The canonical Weil formula expressed through the norm-one group. -/
theorem periodHaarFactor_integral (f : C_c(H, ℂ)) :
    (∫ x, f x ∂Measure.haar) = (periodHaarFactor F α hn : ℂ) *
      ∫ y, ordinarySplitAverage α hn f y ∂(δ₀) := by
  let := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hGL
  have hp : MeasurePreserving j ν (canonicalMeasure F G) := kpTraceLinearQuotientHomeomorph.preserving
  have hc : IsCompatible Δ δ₀ Measure.count ν := kpTraceLinearQuotientHomeomorph.compatible
  let a := ordinarySplitAverage α hn f
  rw [← (canonicalMeasure_isCompatible F G centralSplitTorusCharacter hGL).integral_formula f
    f.continuous f.hasCompactSupport, ← hp.integral_comp (j).toMeasurableEquiv.measurableEmbedding,
    ← hc.integral_formula a a.continuous a.hasCompactSupport, ← integral_const_mul]
  apply integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q
  rw [periodQuotientHomeomorph_mk]
  exact quotientAverage_ordinarySplitAverage α hn f y

variable [LocallyCompactSpace (AdelicGL.determinantNormOne F (r+1))]
  [SecondCountableTopology (AdelicGL.determinantNormOne F (r+1))]

/-- The subgroup scalar cancels the scale for the ordinary split operator. -/
theorem periodHaarFactor_mul_splitScale [(δ₀).IsHaarMeasure] :
    (periodHaarFactor F α hn : ℂ) * kpTraceLinearSplitScale F r α 1 = 1 := by
  obtain ⟨u,hu⟩ := exists_compact_integral_ne_zero (Measure.haar : Measure (H))
    (NeZero.ne _)
  let f : C_c(H, ℂ) := ⟨⟨fun x => u x, Complex.continuous_ofReal.comp u.continuous⟩,
    u.hasCompactSupport.comp_left Complex.ofReal_zero⟩
  have hf : (∫ x, f x ∂Measure.haar) ≠ 0 := by
    change (∫ x, (u x : ℂ) ∂Measure.haar) ≠ 0
    rw [integral_complex_ofReal]
    exact Complex.ofReal_ne_zero.mpr hu
  let d := (e).trans (kpTraceNormSplit (K := F) hn).symm
  have hd := kpTraceSplitAverage_integral d Measure.haar α (δ₀) f f.continuous
    f.hasCompactSupport (fun _ => (1 : ℂ)) continuous_const
  simp only [smul_eq_mul, mul_one, NNReal.smul_def, Complex.real_smul] at hd
  apply mul_right_cancel₀ hf
  rw [one_mul, mul_assoc, kpTraceLinearSplitScale, inv_one, one_mul, ← hd]
  exact (periodHaarFactor_integral α f).symm

end Langlands.KazhdanPatterson.RankTwoMoments
