import Langlands.Endoscopy.EllipticSL2.RealConeQuotient
import Langlands.Analysis.Local.QuotientCompatibleScaling

/-! # Compatible Haar measures realizing the two real cone forms -/

noncomputable section
open scoped MatrixGroups NNReal
open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration Langlands.TraceFormula

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.Cone
attribute [local instance high] orbitMeasurable
attribute [local instance] sl2_locallyCompact sl2_secondCountable orbitBorel
set_option autoImplicit false

variable {x ε : ℝ} (hx : x ^ 2 = 1) (he : ε ^ 2 = 1)

/-- Lebesgue measure in the logarithmic chart, on the actual centralizer quotient. -/
def chartVolume (hx : x ^ 2 = 1) (ε : ℝ) : Measure (orbitQuotient (jordan hx ε)) :=
  volume.map (chartLift hx ε)

include he in
theorem map_chartVolume : (chartVolume hx ε).map chart = volume := by
  rw [chartVolume, map_map (chart_measurable hx ε) (chartLift_continuous he hx).measurable,
    show chart ∘ chartLift hx ε = id from funext (chart_chartLift he hx), map_id]

include he in
theorem chartVolume_scale : quotientScale (chartVolume hx ε) = 1 := by
  rw [quotientScale, map_chartVolume hx he, Measure.volume_eq_prod, Measure.prod_prod]
  simp

include he in
theorem eq_smul_chartVolume {ν : Measure (orbitQuotient (jordan hx ε))}
    [IsFiniteMeasureOnCompacts ν] [NeZero ν]
    (hν : ∀ g : SL(2, ℝ), MeasurePreserving (rightTranslate _ g) ν ν) :
    ν = quotientScale ν • chartVolume hx ε := by
  have hm := (chartLift_continuous he hx).measurable
  calc
    ν = ν.map (chartLift hx ε ∘ chart) := by
      refine (map_id (μ := ν)).symm.trans (Measure.map_congr ?_)
      filter_upwards [ae_chart he hν] with q hq using (chartLift_chart he hq).symm
    _ = _ := by rw [← map_map hm (chart_measurable hx ε), map_chart he hν,
      Measure.map_smul _ hm.aemeasurable]; rfl

include he in
theorem centralizer_iff (g : SL(2, ℝ)) :
    g ∈ orbitCentralizer (jordan hx ε) ↔ g.val 1 0 = 0 ∧ g.val 0 0 = g.val 1 1 := by
  have hε : ε ≠ 0 := by rintro rfl; norm_num at he
  change g⁻¹ * jordan hx ε * g = jordan hx ε ↔ _
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  constructor
  · intro h
    have ha := congrArg (fun δ : SL(2, ℝ) => δ.val 0 0) h
    have hb := congrArg (fun δ : SL(2, ℝ) => δ.val 0 1) h
    simp only [Matrix.SpecialLinearGroup.coe_mul] at ha hb
    simp [jordan, Matrix.mul_apply, Fin.sum_univ_two] at ha hb
    constructor
    · apply mul_left_cancel₀ hε
      linear_combination ha
    · apply mul_left_cancel₀ hε
      linear_combination -hb
  · rintro ⟨ha,hb⟩
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jordan, Matrix.mul_apply, Fin.sum_univ_two, ha, hb] <;> ring

include he in
theorem centralizer_comm (g k : orbitCentralizer (jordan hx ε)) : g * k = k * g := by
  obtain ⟨ha,hb⟩ := (centralizer_iff hx he _).mp g.property
  obtain ⟨hc,hd⟩ := (centralizer_iff hx he _).mp k.property
  apply Subtype.ext
  change g.val * k.val = k.val * g.val
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, hc, hd] <;> ring

private theorem centralizer_closed (hx : x ^ 2 = 1) (ε : ℝ) :
    IsClosed (orbitCentralizer (jordan hx ε) : Set (SL(2, ℝ))) := by
  rw [show orbitCentralizer (jordan hx ε) = Subgroup.centralizer {jordan hx ε} from
    twistedCentralizer_id _]
  exact Set.isClosed_centralizer _

section
variable [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure]

omit [BorelSpace (SL(2, ℝ))] in
include he in
theorem centralizer_rightInvariant (dc : Measure (orbitCentralizer (jordan hx ε)))
    [dc.IsHaarMeasure] : dc.IsMulRightInvariant := by
  constructor
  intro c
  rw [show (fun g => g * c) = (fun g => c * g) from funext fun g => centralizer_comm hx he g c,
    map_mul_left_eq_self]

theorem exists_compatible (hx : x ^ 2 = 1) (ε : ℝ)
    (dc : Measure (orbitCentralizer (jordan hx ε))) [dc.IsHaarMeasure] [dc.IsMulRightInvariant] :
    ∃ ν, IsCompatible (orbitCentralizer (jordan hx ε)) μ dc ν := by
  have := sl2_rightInvariant μ
  let _ : LocallyCompactSpace (orbitCentralizer (jordan hx ε)) :=
    (centralizer_closed hx ε).locallyCompactSpace
  have : TopologicalSpace.PseudoMetrizableSpace (orbitCentralizer (jordan hx ε)) :=
    Topology.IsInducing.subtypeVal.pseudoMetrizableSpace
  have : dc.Regular := Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure dc
  exact compatibleMeasureExists _ (centralizer_closed hx ε) μ dc

include he in
theorem compatible_chartVolume :
    ∃ dc : Measure (orbitCentralizer (jordan hx ε)), dc.IsHaarMeasure ∧
      ∃ _ : dc.IsMulRightInvariant,
        IsCompatible (orbitCentralizer (jordan hx ε)) μ dc (chartVolume hx ε) := by
  let _ : LocallyCompactSpace (orbitCentralizer (jordan hx ε)) :=
    (centralizer_closed hx ε).locallyCompactSpace
  let dc := (Measure.haar : Measure (orbitCentralizer (jordan hx ε)))
  have := centralizer_rightInvariant hx he dc
  obtain ⟨ν, hν⟩ := exists_compatible μ hx ε dc
  have : ν.Regular := hν.regular
  have : NeZero ν := ⟨hν.nonzero⟩
  have hp := (quotientScale_pos he hν.right_invariant).ne'
  let dc' := quotientScale ν • dc
  have hd : dc'.IsHaarMeasure := IsHaarMeasure.nnreal_smul _ hp
  have hi := centralizer_rightInvariant hx he dc'
  obtain ⟨ν', hν'⟩ := exists_compatible μ hx ε dc'
  have h := hν.smul_eq_smul (centralizer_closed hx ε) hν' (a := 1) (b := quotientScale ν)
    (one_smul _ _).symm rfl
  rw [one_smul] at h
  have hu : ν' = chartVolume hx ε := by
    have hh := congrArg (fun m : Measure (orbitQuotient (jordan hx ε)) => (quotientScale ν)⁻¹ • m)
      (h.trans (eq_smul_chartVolume hx he hν.right_invariant))
    simpa only [inv_smul_smul₀ hp] using hh
  exact ⟨dc', hd, hi, hu ▸ hν'⟩

end

include he in
theorem chartVolume_orbital (f : groupTests) :
    Integrable (twistedOrbitFunction (MonoidHom.id _) (jordan hx ε) f.val) (chartVolume hx ε) ∧
    orbitalIntegral (jordan hx ε) (chartVolume hx ε) f.val = form hx he f := by
  let _ : MeasurableSpace (SL(2, ℝ)) := borel _
  have : BorelSpace (SL(2, ℝ)) := ⟨rfl⟩
  obtain ⟨_, _, _, h⟩ := compatible_chartVolume hx he Measure.haar
  have : (chartVolume hx ε).Regular := h.regular
  have : NeZero (chartVolume hx ε) := ⟨h.nonzero⟩
  refine ⟨integrable_orbit he h.right_invariant f, ?_⟩
  rw [orbitalIntegral_eq he h.right_invariant, chartVolume_scale hx he, NNReal.coe_one, one_smul]

end Langlands.Endoscopy.EllipticSL2.RealSheets.Cone
