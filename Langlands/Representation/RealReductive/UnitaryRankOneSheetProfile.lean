import Batteries.Tactic.OpenPrivate
import Langlands.Representation.RealReductive.UnitaryRankOneRadialIntegral
import Langlands.Shimura.PEL.HarrisShelstadRankOneOrbitalLimit

/-!
# Individual elliptic sheets of the rank-one discriminant

Restricting the fiber measure to one sheet gives the radial integral over that
branch. Reflection of the axial coordinate exchanges the two sheets.
-/

open Filter Function Langlands.Shimura.KottwitzReal MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Langlands.RealReductive

noncomputable section

local notation "V" => ℝ × ℂ
local notation "Θ" => Ioo (-π) π

open private angleIntegral polarTest lipschitzWith_angleIntegral angleIntegral_zero
  from Langlands.Shimura.PEL.HarrisShelstadRankOneFiberLimit

/-- The orbit profile on the positive elliptic sheet after multiplication
by the positive frequency parameter, with an axial upper cutoff. -/
def unitaryRankOneSheetProfile (R : ℝ) (f : V → ℂ) (t : ℝ) : ℂ :=
  (2 : ℝ)⁻¹ • unitaryRankOneRadialIntegral (angleIntegral f) R t

/-- The positive-sheet profile has right derivative `-π • f (0, 0)`.
The factor `π` is half the angular length. -/
theorem hasDerivWithinAt_unitaryRankOneSheetProfile {R : ℝ} (hR : 0 < R)
    {f : V → ℂ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    HasDerivWithinAt (unitaryRankOneSheetProfile R f) ((-π : ℝ) • f (0, 0)) (Ici 0) 0 := by
  have hLip := lipschitzWith_angleIntegral hf
  have hK (r : ℝ) : LipschitzWith (K * (2 * π).toNNReal) (fun a => angleIntegral f (r, a)) := by
    simpa only [mul_one, Function.comp_def] using hLip.comp (LipschitzWith.prodMk_left r)
  have h := (hasDerivWithinAt_unitaryRankOneRadialIntegral
    hLip.continuous hK hR).const_smul (2 : ℝ)⁻¹
  have hval : (2 : ℝ)⁻¹ • (-angleIntegral f (0, 0)) = (-π : ℝ) • f (0, 0) := by
    rw [angleIntegral_zero, ← neg_smul, smul_smul]
    congr 1
    ring
  rw [hval] at h
  exact h

private theorem rankOneQuadraticForm_axis (t : ℝ) :
    rankOneQuadraticForm (-1) (t, 0) = t ^ 2 := by
  simp [rankOneQuadraticForm]

/-- Multiplying the normalized elliptic orbital integral by the positive
frequency parameter gives the radial profile. The test vanishes above the
axial cutoff. -/
theorem smul_rankOneNormalizedOrbitIntegral_eq_sheetProfile {t R : ℝ}
    (ht : 0 < t) (htR : t ≤ R) {f : V → ℂ} (hf : Continuous f)
    (hcut : ∀ p : V, R < p.1 → f p = 0) :
    t • rankOneNormalizedOrbitIntegral 1 (t, 0) f = unitaryRankOneSheetProfile R f t := by
  let S := {r : ℝ | 0 < (-1 : ℝ) * (t ^ 2 - r ^ 2)}
  let P := rankOneFiberPoint (-1) (t ^ 2)
  let O := rankOneOrbit 1 (t, 0)
  have hO : MeasurableSet O := (harrisShelstadRankOneClosedOrbits.1 _ ht.ne').measurableSet
  have hP : Continuous P := (continuous_rankOneFiberPoint (-1)).comp
    (continuous_const.prodMk continuous_id)
  have hpre : P ⁻¹' O ∩ S ×ˢ Θ = Ioi t ×ˢ Θ := by
    ext p
    have he : (-1 : ℝ) * (t ^ 2 - p.1 ^ 2) = p.1 ^ 2 - t ^ 2 := by ring
    change (P p ∈ rankOneOrbit 1 (t, 0) ∧ (0 < (-1 : ℝ) * (t ^ 2 - p.1 ^ 2) ∧
      p.2 ∈ Θ)) ↔ (t < p.1 ∧ p.2 ∈ Θ)
    rw [rankOneOrbit_elliptic ht.ne']
    change ((rankOneQuadraticForm (-1) (P p) = t ^ 2 ∧ 1 ≤ p.1 / t) ∧
      (0 < (-1 : ℝ) * (t ^ 2 - p.1 ^ 2) ∧ p.2 ∈ Θ)) ↔ (t < p.1 ∧ p.2 ∈ Θ)
    rw [le_div_iff₀ ht, one_mul]
    refine ⟨fun h => ⟨lt_of_le_of_ne h.1.2 ?_, h.2.2⟩, fun h => ?_⟩
    · intro heq
      simpa [he, heq] using h.2.1
    · have hpos : 0 < (-1 : ℝ) * (t ^ 2 - p.1 ^ 2) := by
        rw [he, sub_pos]
        exact (sq_lt_sq₀ ht.le (ht.trans h.1).le).2 h.1
      exact ⟨⟨rankOneQuadraticForm_fiberPoint _ _ _ (by norm_num) hpos.le, h.1.le⟩,
        hpos, h.2⟩
  have htrim : (∫ p in Ioi t ×ˢ Θ, f (P p)) = ∫ p in Ioc t R ×ˢ Θ, f (P p) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo)
      (prod_mono Ioc_subset_Ioi_self Subset.rfl)
    intro p hp
    exact hcut (P p) (lt_of_not_ge fun h => hp.2 ⟨⟨hp.1.1, h⟩, hp.1.2⟩)
  have hi : IntegrableOn (f ∘ P) (Ioc t R ×ˢ Θ) (volume : Measure (ℝ × ℝ)) :=
    ((hf.comp hP).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  change Integrable (f ∘ P) (((volume : Measure ℝ).prod volume).restrict
    (Ioc t R ×ˢ Θ)) at hi
  rw [← Measure.prod_restrict] at hi
  rw [rankOneNormalizedOrbitIntegral, show rankOneSignatureSign 1 = -1 from rfl,
    rankOneQuadraticForm_axis, abs_of_nonneg (sq_nonneg t), Real.sqrt_sq ht.le, ← mul_smul,
    mul_inv_cancel₀ ht.ne', one_smul]
  change (∫ p, f p ∂(rankOneFiberMeasure (-1) (t ^ 2)).restrict O) = _
  change (∫ p, f p ∂((2 : ℝ≥0∞)⁻¹ • Measure.map P
    ((volume : Measure (ℝ × ℝ)).restrict (S ×ˢ Θ))).restrict O) = _
  rw [Measure.restrict_smul, integral_smul_measure,
    Measure.restrict_map hP.measurable hO, Measure.restrict_restrict (hO.preimage hP.measurable),
    hpre, integral_map hP.measurable.aemeasurable hf.measurable.aestronglyMeasurable, htrim]
  change (2 : ℝ≥0∞)⁻¹.toReal • (∫ p, (f ∘ P) p ∂((volume : Measure ℝ).prod volume).restrict
    (Ioc t R ×ˢ Θ)) = _
  rw [← Measure.prod_restrict, integral_prod _ hi, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    unitaryRankOneSheetProfile, unitaryRankOneRadialIntegral, intervalIntegral.integral_of_le htR]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun r => by
    have he : (-1 : ℝ) * (t ^ 2 - r ^ 2) = r ^ 2 - t ^ 2 := by ring
    simp only [angleIntegral, polarTest, Function.comp_apply, P, rankOneFiberPoint, he]

private def reflectRankOne : V ≃ₜ V :=
  (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℂ)

/-- The negative elliptic sheet is the axial reflection of the positive
sheet, with the same normalized measure. -/
theorem rankOneNormalizedOrbitIntegral_neg_axis {t : ℝ} (ht : 0 < t) (f : V → ℂ) :
    rankOneNormalizedOrbitIntegral 1 (-t, 0) f =
      rankOneNormalizedOrbitIntegral 1 (t, 0) (fun p => f (-p.1, p.2)) := by
  let L := reflectRankOne
  have hL : MeasurePreserving L volume volume :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id _)
  have hq (p : V) : rankOneQuadraticForm (-1) (L p) = rankOneQuadraticForm (-1) p := by
    change (-p.1) ^ 2 + (-1 : ℝ) * Complex.normSq p.2 = p.1 ^ 2 + (-1 : ℝ) * Complex.normSq p.2
    rw [neg_sq]
  have hμ := harrisShelstadRankOneFiberInvariance (-1) (by norm_num) L hL hq (t ^ 2)
  have hpre : L ⁻¹' rankOneOrbit 1 (-t, 0) = rankOneOrbit 1 (t, 0) := by
    rw [rankOneOrbit_elliptic ht.ne', rankOneOrbit_elliptic (neg_ne_zero.mpr ht.ne'), neg_sq]
    ext p
    change (rankOneQuadraticForm (-1) (L p) = t ^ 2 ∧ 1 ≤ (-p.1) / (-t)) ↔
      (rankOneQuadraticForm (-1) p = t ^ 2 ∧ 1 ≤ p.1 / t)
    rw [hq, neg_div_neg_eq]
  have hO : MeasurableSet (rankOneOrbit 1 (-t, 0)) :=
    (harrisShelstadRankOneClosedOrbits.1 _ (neg_ne_zero.mpr ht.ne')).measurableSet
  have hres := hμ.restrict_preimage hO
  rw [hpre] at hres
  simp only [rankOneNormalizedOrbitIntegral, show rankOneSignatureSign 1 = -1 from rfl,
    rankOneQuadraticForm_axis, neg_sq]
  congr 1
  exact (hres.integral_comp L.measurableEmbedding f).symm

end

end Langlands.RealReductive
