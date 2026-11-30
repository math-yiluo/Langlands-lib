import Langlands.Analysis.Local.QuotientCompactOpenOrbitProof
import Langlands.Analysis.Local.QuotientMass

/-! # Volume of a compact open orbit in a left quotient -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration
open scoped ENNReal

namespace Langlands.Plancherel

/-- **Mass of the image of a compact open subgroup in a left quotient.** For a closed
subgroup `H` of `X` and compatible measures, the image of a compact open subgroup `J` of `X`
in `H \ X` has mass `μ(J) / μ_H(H ∩ J)`. -/
theorem measureReal_compactOpenQuotientOrbit {X : Type*} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] [MeasurableSpace X] [BorelSpace X] {H : Subgroup X}
    [MeasurableSpace H] [BorelSpace H] [MeasurableMul H]
    (hH : IsClosed (H : Set X)) (J : OpenSubgroup X) (hJ : IsCompact (J : Set X))
    (μ : Measure X) (μH : Measure H)
    [μH.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μH] [μH.IsOpenPosMeasure]
    [MeasurableSpace (Induction.LeftQuotient H)] [BorelSpace (Induction.LeftQuotient H)]
    (ν : Measure (Induction.LeftQuotient H)) (hν : IsCompatible H μ μH ν) :
    (ν (compactOpenQuotientOrbit H J)).toReal =
      (μ (J : Set X)).toReal / (μH (Subtype.val ⁻¹' (J : Set X))).toReal := by
  let Ω := compactOpenQuotientOrbit H J
  let c := (μH (Subtype.val ⁻¹' (J : Set X))).toReal
  let A := (J : Set X).indicator (fun _ => (1 : ℂ))
  have hcOpen : IsOpen (Subtype.val ⁻¹' (J : Set X) : Set H) :=
    J.isOpen.preimage continuous_subtype_val
  have hcCompact : IsCompact (Subtype.val ⁻¹' (J : Set X) : Set H) :=
    hH.isClosedEmbedding_subtypeVal.isCompact_preimage hJ
  have hcpos : 0 < c :=
    ENNReal.toReal_pos (hcOpen.measure_pos μH ⟨1, J.one_mem⟩).ne' hcCompact.measure_lt_top.ne
  have hAclopen : IsClopen (J : Set X) := ⟨J.isClosed, J.isOpen⟩
  have hACont : Continuous A := hAclopen.continuous_indicator continuous_const
  have hASupp : HasCompactSupport A :=
    HasCompactSupport.of_support_subset_isCompact hJ Set.support_indicator_subset
  have hav : quotientAverage H μH A = fun z => (c : ℂ) * Ω.indicator (fun _ => 1) z := by
    funext z
    have hz := quotientAverage_compactOpen_leftCoset_indicator H μH J (1 : X) z
    simp only [inv_one, one_mul, mul_one] at hz
    change quotientAverage H μH A z = Ω.indicator (fun _ => (c : ℂ)) z at hz
    rw [hz]
    by_cases h : z ∈ Ω <;> simp [h]
  have hintegral := hν.integral_formula A hACont hASupp
  rw [hav, integral_const_mul,
    integral_indicator_const _ (isOpen_compactOpenQuotientOrbit H J).measurableSet,
    measureReal_def, Complex.real_smul, mul_one] at hintegral
  change (c : ℂ) * ((ν Ω).toReal : ℂ) =
    ∫ g, (J : Set X).indicator (fun _ => (1 : ℂ)) g ∂μ at hintegral
  rw [integral_indicator_const _ J.isOpen.measurableSet, measureReal_def,
    Complex.real_smul, mul_one, ← Complex.ofReal_mul] at hintegral
  exact (eq_div_iff hcpos.ne').mpr ((mul_comm _ _).trans (Complex.ofReal_injective hintegral))

end Langlands.Plancherel
