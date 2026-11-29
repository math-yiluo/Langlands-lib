import Langlands.Analysis.Local.QuotientNormalizingFunction
import Langlands.JacquetLanglands.DivisionDeterminantWindow
import Langlands.JacquetLanglands.DivisionWeylMeasure

/-! # Torus window volumes and normalized Weyl measures for division units -/

noncomputable section

namespace Langlands.JacquetLanglands.DivisionWeylTorus

open Langlands.BaseChange Langlands.Plancherel Langlands.QuotientIntegration
open MeasureTheory Measure Set _root_.Topology
open scoped ENNReal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u

variable {F D : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] [Algebra.IsCentral F D] [TopologicalSpace D] [IsModuleTopology F D]
  [MeasurableSpace Dˣ]

/-- The volume cut out by the determinant window in a torus. -/
def windowVolume (T : DivisionWeylTorus F D) (μT : Measure T.val) : ℝ≥0∞ :=
  μT (Subtype.val ⁻¹' divisionDeterminantWindow F D)

/-- Positive mass of the torus window for any Haar measure on the torus. -/
theorem windowVolume_pos (T : DivisionWeylTorus F D) (μT : Measure T.val) [μT.IsHaarMeasure] :
    0 < T.windowVolume μT := by
  refine ((isClopen_divisionDeterminantWindow F D).2.preimage continuous_subtype_val).measure_pos
    μT ⟨1, ?_⟩
  change (1 : Dˣ) ∈ divisionDeterminantWindow F D
  simp [divisionDeterminantWindow, degreeWindow, Module.finrank_pos (R := F) (M := D)]

/-- The torus window has finite Haar mass. -/
theorem windowVolume_lt_top (T : DivisionWeylTorus F D) (μT : Measure T.val) [μT.IsHaarMeasure] :
    T.windowVolume μT < ⊤ :=
  (T.isClosed_subgroup.isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_divisionDeterminantWindow F D)).measure_lt_top

variable [IsTopologicalGroup Dˣ] [BorelSpace Dˣ]

/-- Translating the determinant window by an ambient unit leaves its volume on the torus fixed. -/
theorem measure_mul_mem_window_eq (T : DivisionWeylTorus F D) (μT : Measure T.val)
    [μT.IsMulLeftInvariant] (x : Dˣ) :
    μT {t | t.val * x ∈ divisionDeterminantWindow F D} = T.windowVolume μT := by
  obtain ⟨ϖ, hϖ⟩ := fieldOrderUnits_surjective F (Multiplicative.ofAdd 1)
  let w := (divisionNormOrder F D).comp T.val.subtype
  let ϖD := Units.map (algebraMap F D).toMonoidHom ϖ
  have hϖD : ϖD ∈ Subgroup.center Dˣ :=
    Subgroup.mem_center_iff.mpr fun g => Units.ext (Algebra.commutes ϖ.val g.val).symm
  let s : T.val := ⟨ϖD, T.center_le hϖD⟩
  have hs : (w s).toAdd = Module.finrank F D := by
    change (divisionNormOrder F D ϖD).toAdd = _
    rw [show ϖD = Units.map (algebraMap F D).toMonoidHom ϖ from rfl,
      divisionNormOrder_scalar, hϖ, toAdd_pow, nsmul_eq_mul]
    exact mul_one _
  have hwm : Measurable fun t : T.val => (w t).toAdd :=
    (continuous_toAdd.comp ((divisionNormOrder_isLocallyConstant F D).continuous.comp
      continuous_subtype_val)).measurable
  have hpos : 0 < Module.finrank F D := Module.finrank_pos
  have hset : {t : T.val | t.val * x ∈ divisionDeterminantWindow F D} =
      univ ∩ degreeWindow w (Module.finrank F D) (-(divisionNormOrder F D x).toAdd) := by
    ext t
    simp only [divisionDeterminantWindow, degreeWindow, mem_ofPred_eq, map_mul, toAdd_mul,
      univ_inter, w, MonoidHom.comp_apply, Subgroup.coe_subtype]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega
  rw [hset, measure_inter_degreeWindow_eq w hwm hpos hs μT MeasurableSet.univ
    (fun _ _ => Iff.rfl) _ 0, univ_inter]
  rfl

/-- The ambient Haar mass of the division determinant window is the product of the torus
    window volume and the total compatible left-coset measure. -/
theorem measure_window_eq_mul (T : DivisionWeylTorus F D) (μ : Measure Dˣ) [μ.IsHaarMeasure]
    (μT : Measure T.val) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
    (ν : Measure (LeftQuotient T.val)) (hν : IsCompatible T.val μ μT ν) :
    μ (divisionDeterminantWindow F D) = T.windowVolume μT * ν univ := by
  let : T2Space Dˣ := units_t2Space F D
  let : LocallyCompactSpace Dˣ := units_locallyCompactSpace F D
  let : SecondCountableTopology Dˣ := units_secondCountableTopology (F := F)
  let W := divisionDeterminantWindow F D
  have hWm : MeasurableSet W := (isClopen_divisionDeterminantWindow F D).2.measurableSet
  rw [← lintegral_indicator_one hWm,
    hν.lintegral_eq_lintegral_quotientAverageENNReal T.isClosed_subgroup _
      (measurable_one.indicator hWm), ← lintegral_const]
  apply lintegral_congr
  intro q
  induction q using Quotient.inductionOn with
  | h x =>
    let V : Set T.val := {t | t.val * x ∈ W}
    have hVm : MeasurableSet V := hWm.preimage (continuous_subtype_val.mul_const x).measurable
    rw [quotientAverageENNReal_mk, ← T.measure_mul_mem_window_eq μT x]
    change (∫⁻ t : T.val, W.indicator 1 (t.val * x) ∂μT) = μT V
    rw [← lintegral_indicator_one hVm]
    apply lintegral_congr
    intro t
    by_cases ht : t.val * x ∈ W
    · rw [indicator_of_mem ht, indicator_of_mem (show t ∈ V from ht)]
      rfl
    · rw [indicator_of_notMem ht, indicator_of_notMem (show t ∉ V from ht)]

variable [CharZero F] [MeasurableSpace (Dˣ ⧸ Subgroup.center Dˣ)]

/-- The regular points of the torus in the division determinant window. -/
def windowPoints (T : DivisionWeylTorus F D) : Set T.regularPoints :=
  {t | t.val.val ∈ divisionDeterminantWindow F D}

/-- The central-quotient Weyl measure contributed by a torus, divided by its window volume
    and its rational Weyl order. -/
def centralOrbitMeasure (T : DivisionWeylTorus F D) (μT : Measure T.val) :
    Measure (Dˣ ⧸ Subgroup.center Dˣ) :=
  ((Nat.card T.RationalWeylGroup : ℝ≥0∞)⁻¹ * (T.windowVolume μT)⁻¹) •
    ((((μT.comap Subtype.val).restrict T.windowPoints).withDensity
      fun t => (T.discriminantWeight t : ℝ≥0∞)).map
        fun t => (QuotientGroup.mk t.val.val : Dˣ ⧸ Subgroup.center Dˣ))

end Langlands.JacquetLanglands.DivisionWeylTorus
