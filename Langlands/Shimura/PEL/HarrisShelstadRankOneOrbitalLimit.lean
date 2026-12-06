import Langlands.Shimura.PEL.HarrisShelstadRankOneFiberLimit
import Langlands.Shimura.PEL.HarrisShelstadRankOneQuotientNormalization

/-! The signed limit in the rank-one Lie algebra with trace-normalized orbital measure. -/

noncomputable section

open Filter Langlands.QuotientIntegration MeasureTheory Set
open scoped ENNReal NNReal Real Topology

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

local notation "V" => ℝ × ℂ

/-- The integral of a test on a discriminant orbit with the trace normalization factor. -/
def rankOneNormalizedOrbitIntegral (r : ℕ) (p : V) (f : V → ℂ) : ℂ :=
  let ε := rankOneSignatureSign r
  let s := rankOneQuadraticForm ε p
  (Real.sqrt |s|)⁻¹ • (∫ y in rankOneOrbit r p, f y ∂rankOneFiberMeasure ε s)

/-- Integration on the trace-normalized quotient equals integration on the discriminant orbit
with its normalized fiber measure. -/
theorem integral_rankOneOrbitMap_eq_normalized {r : ℕ} {p : V}
    [MeasurableSpace (LeftQuotient (rankOneCentralizer r p))]
    [BorelSpace (LeftQuotient (rankOneCentralizer r p))]
    (hc : IsClosed (rankOneOrbit r p)) (ν : Measure (LeftQuotient (rankOneCentralizer r p)))
    (hν : ν = ENNReal.ofReal ((Real.sqrt |rankOneQuadraticForm (rankOneSignatureSign r) p|)⁻¹) •
      rankOneQuotientFiberMeasure hc) {f : V → ℂ} (hf : Continuous f) :
    (∫ q, f (rankOneOrbitMap hc q) ∂ν) = rankOneNormalizedOrbitIntegral r p f := by
  rw [hν, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    ← integral_map (measurableEmbedding_rankOneOrbitMap hc).measurable.aemeasurable
      hf.measurable.aestronglyMeasurable, map_rankOneQuotientFiberMeasure]
  rfl

/-- A representative of the indefinite elliptic sheet through `(t, 0)` with nonzero real
second coordinate when `t ≠ 0`. -/
def rankOneEllipticRepresentative (t : ℝ) : V := (t * Real.sqrt 2, (|t| : ℝ))

@[simp] theorem rankOneQuadraticForm_ellipticRepresentative (t : ℝ) :
    rankOneQuadraticForm (-1) (rankOneEllipticRepresentative t) = t ^ 2 := by
  simp only [rankOneEllipticRepresentative, rankOneQuadraticForm, Complex.normSq_ofReal, neg_one_mul,
    ← pow_two, sq_abs, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem rankOneOrbit_ellipticRepresentative {t : ℝ} (ht : t ≠ 0) :
    rankOneOrbit 1 (rankOneEllipticRepresentative t) = rankOneOrbit 1 (t, 0) := by
  apply MulAction.orbit_eq_iff.mpr
  change rankOneEllipticRepresentative t ∈ rankOneOrbit 1 (t, 0)
  rw [rankOneOrbit_elliptic ht]
  refine ⟨rankOneQuadraticForm_ellipticRepresentative _, ?_⟩
  change 1 ≤ t * Real.sqrt 2 / t
  rw [mul_comm, mul_div_cancel_right₀ _ ht]
  exact Real.le_sqrt_of_sq_le (by norm_num)

theorem rankOneOrbit_definiteRepresentative (t : ℝ) :
    rankOneOrbit 2 (0, (t : ℂ)) = {p : V | rankOneQuadraticForm 1 p = t ^ 2} := by
  rw [← rankOneOrbit_definite]
  apply MulAction.orbit_eq_iff.mpr
  change (0, (t : ℂ)) ∈ rankOneOrbit 2 (t, 0)
  rw [rankOneOrbit_definite]
  simp [rankOneQuadraticForm, Complex.normSq_ofReal, pow_two]

private theorem rankOneOrbit_elliptic_pair {t : ℝ} (ht : 0 < t) :
    let A := rankOneOrbit 1 (t, 0)
    let B := rankOneOrbit 1 (-t, 0)
    Disjoint A B ∧ A ∪ B = {p : V | rankOneQuadraticForm (-1) p = t ^ 2} := by
  rw [rankOneOrbit_elliptic ht.ne', rankOneOrbit_elliptic (neg_ne_zero.mpr ht.ne'), neg_sq]
  have hleft (p : V) : 1 ≤ p.1 / t ↔ t ≤ p.1 := by
    rw [le_div_iff₀ ht, one_mul]
  have hright (p : V) : 1 ≤ p.1 / -t ↔ p.1 ≤ -t := by
    rw [le_div_iff_of_neg (neg_neg_of_pos ht), one_mul]
  constructor
  · apply Set.disjoint_left.mpr
    intro p hp hq
    have hl := (hleft p).mp hp.2
    have hr := (hright p).mp hq.2
    linarith
  · ext p
    constructor
    · rintro (hp | hp)
      · exact hp.1
      · exact hp.1
    · intro hp
      have hs : t ^ 2 ≤ p.1 ^ 2 := by
        change rankOneQuadraticForm (-1) p = t ^ 2 at hp
        rw [rankOneQuadraticForm] at hp
        nlinarith [Complex.normSq_nonneg p.2]
      have h := (sq_le_sq₀ ht.le (abs_nonneg p.1)).mp (by simpa only [sq_abs] using hs)
      rcases le_abs.mp h with h | h
      · exact Or.inl ⟨hp, (hleft p).mpr h⟩
      · exact Or.inr ⟨hp, (hright p).mpr (le_neg.mp h)⟩

theorem rankOneNormalizedOrbitIntegral_elliptic_pair {t : ℝ} (ht : 0 < t)
    {f : V → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    rankOneNormalizedOrbitIntegral 1 (rankOneEllipticRepresentative t) f +
      rankOneNormalizedOrbitIntegral 1 (rankOneEllipticRepresentative (-t)) f =
      t⁻¹ • (∫ y, f y ∂rankOneFiberMeasure (-1) (t ^ 2)) := by
  let μ := rankOneFiberMeasure (-1) (t ^ 2)
  obtain ⟨hdisj, hUnion⟩ := rankOneOrbit_elliptic_pair ht
  have hmass : μ.restrict (rankOneOrbit 1 (t, 0) ∪ rankOneOrbit 1 (-t, 0)) = μ := by
    rw [hUnion]
    exact Measure.restrict_eq_self_of_ae_mem (rankOneQuadraticForm_ae_eq (-1) (t ^ 2) (by norm_num))
  have hfμ : Integrable f μ := hf.integrable_of_hasCompactSupport hfc
  have hsign : rankOneSignatureSign 1 = -1 := rfl
  simp only [rankOneNormalizedOrbitIntegral, hsign,
    rankOneQuadraticForm_ellipticRepresentative, neg_sq, abs_of_nonneg (sq_nonneg t),
    Real.sqrt_sq ht.le, rankOneOrbit_ellipticRepresentative ht.ne',
    rankOneOrbit_ellipticRepresentative (neg_ne_zero.mpr ht.ne'), ← smul_add]
  congr 1
  change (∫ y in rankOneOrbit 1 (t, 0), f y ∂μ) + (∫ y in rankOneOrbit 1 (-t, 0), f y ∂μ) = _
  rw [← integral_add_measure hfμ.restrict hfμ.restrict,
    ← Measure.restrict_union hdisj (harrisShelstadRankOneClosedOrbits.1 _ (neg_ne_zero.mpr ht.ne')).measurableSet,
    hmass]

theorem rankOneNormalizedOrbitIntegral_split {t : ℝ} (ht : 0 < t) (f : V → ℂ) :
    rankOneNormalizedOrbitIntegral 1 (0, (t : ℂ)) f =
      t⁻¹ • (∫ y, f y ∂rankOneFiberMeasure (-1) (-(t ^ 2))) := by
  have hs : rankOneQuadraticForm (-1) (0, (t : ℂ)) = -(t ^ 2) := by
    simp [rankOneQuadraticForm, Complex.normSq_ofReal, pow_two]
  have hsign : rankOneSignatureSign 1 = -1 := rfl
  have hμ : (rankOneFiberMeasure (-1) (-(t ^ 2))).restrict
      {p : V | rankOneQuadraticForm (-1) p = -(t ^ 2)} = rankOneFiberMeasure (-1) (-(t ^ 2)) :=
    Measure.restrict_eq_self_of_ae_mem (rankOneQuadraticForm_ae_eq (-1) (-(t ^ 2)) (by norm_num))
  rw [rankOneNormalizedOrbitIntegral, hsign, hs, abs_neg,
    abs_of_nonneg (sq_nonneg t), Real.sqrt_sq ht.le, rankOneOrbit_split ht]
  rw [hμ]

theorem rankOneNormalizedOrbitIntegral_definite {t : ℝ} (ht : 0 < t) (f : V → ℂ) :
    rankOneNormalizedOrbitIntegral 2 (0, (t : ℂ)) f =
      t⁻¹ • (∫ y, f y ∂rankOneFiberMeasure 1 (t ^ 2)) := by
  have hs : rankOneQuadraticForm 1 (0, (t : ℂ)) = t ^ 2 := by
    simp [rankOneQuadraticForm, Complex.normSq_ofReal, pow_two]
  have hsign : rankOneSignatureSign 2 = 1 := rfl
  have hμ : (rankOneFiberMeasure 1 (t ^ 2)).restrict
      {p : V | rankOneQuadraticForm 1 p = t ^ 2} = rankOneFiberMeasure 1 (t ^ 2) :=
    Measure.restrict_eq_self_of_ae_mem (rankOneQuadraticForm_ae_eq 1 (t ^ 2) (by norm_num))
  rw [rankOneNormalizedOrbitIntegral, hsign, hs,
    abs_of_nonneg (sq_nonneg t), Real.sqrt_sq ht.le, rankOneOrbit_definiteRepresentative]
  rw [hμ]

/-- The volume of a trace-normalized definite orbit is `2π`. -/
theorem rankOneNormalizedOrbitIntegral_definite_one {t : ℝ} (ht : 0 < t) :
    rankOneNormalizedOrbitIntegral 2 (0, (t : ℂ)) (fun _ => 1) = (2 * π : ℝ) := by
  rw [rankOneNormalizedOrbitIntegral_definite ht, integral_const, measureReal_def,
    rankOneFiberMeasure_definite_univ ht, ENNReal.toReal_ofReal (by positivity), smul_smul]
  have h : t⁻¹ * (2 * π * t) = 2 * π := by
    field_simp [ht.ne']
  rw [h, Complex.real_smul, mul_one]

/-- The definite orbital limit and the limit of the two elliptic sheets minus the split orbit.
All the integrals have the real trace normalization. -/
def HarrisShelstadRankOneOrbitalLimitStatement : Prop :=
  ∀ (f : V → ℂ) (L : ℝ≥0), LipschitzWith L f → HasCompactSupport f →
    Tendsto (fun t : ℝ => rankOneNormalizedOrbitIntegral 1 (rankOneEllipticRepresentative t) f +
      rankOneNormalizedOrbitIntegral 1 (rankOneEllipticRepresentative (-t)) f -
      rankOneNormalizedOrbitIntegral 1 (0, (t : ℂ)) f)
      (𝓝[>] 0) (𝓝 (-(2 * π : ℝ) • f (0, 0))) ∧
    Tendsto (fun t : ℝ => rankOneNormalizedOrbitIntegral 2 (0, (t : ℂ)) f)
      (𝓝[>] 0) (𝓝 ((2 * π : ℝ) • f (0, 0)))

theorem harrisShelstadRankOneOrbitalLimit : HarrisShelstadRankOneOrbitalLimitStatement := by
  intro f L hf hfc
  obtain ⟨hindef, hdef⟩ := harrisShelstadRankOneFiberLimit f L hf hfc
  have hπ : 0 < 2 * π := by positivity
  have hscalar {t : ℝ} (ht : 0 < t) : (2 * π) * (2 * π * t)⁻¹ = t⁻¹ := by
    field_simp [hπ.ne', ht.ne']
  constructor
  · have hl := (tendsto_const_nhds (x := (2 * π : ℝ))).smul hindef
    rw [smul_neg, ← neg_smul] at hl
    refine hl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [rankOneNormalizedOrbitIntegral_elliptic_pair ht hf.continuous hfc,
      rankOneNormalizedOrbitIntegral_split ht, smul_smul, hscalar ht, smul_sub]
  · refine ((tendsto_const_nhds (x := (2 * π : ℝ))).smul hdef).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [rankOneNormalizedOrbitIntegral_definite ht, smul_smul, hscalar ht]

theorem harrisShelstadRankOneOrbitalLimit_of_split_vanishing {f : V → ℂ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (hfc : HasCompactSupport f)
    (hvan : ∀ᶠ t : ℝ in 𝓝[>] 0, rankOneNormalizedOrbitIntegral 1 (0, (t : ℂ)) f = 0) :
    Tendsto (fun t : ℝ => rankOneNormalizedOrbitIntegral 1 (rankOneEllipticRepresentative t) f +
      rankOneNormalizedOrbitIntegral 1 (rankOneEllipticRepresentative (-t)) f)
      (𝓝[>] 0) (𝓝 (-(2 * π : ℝ) • f (0, 0))) := by
  refine (harrisShelstadRankOneOrbitalLimit f L hf hfc).1.congr' ?_
  filter_upwards [hvan] with t ht
  rw [ht, sub_zero]

end Langlands.Shimura.KottwitzReal
