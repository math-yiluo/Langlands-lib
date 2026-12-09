import Langlands.Analysis.Local.ModularCharacterContinuity
import Langlands.Representation.Archimedean.CoverOppositeModularMeasure
import Langlands.Representation.Archimedean.CoverOppositeParameterGrowth
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Integrable envelopes for the modular opposite-chart measure

The parabolic modular character is trivial on the contracting subgroup.
Its restriction to the lifted split group is the exponential of a real
linear form. This gives a polynomial bound for the chart density.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Filter Langlands.Archimedean Langlands.Haar Langlands.LinearLieGroup
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal NNReal _root_.Topology

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)

local notation "H" => P.coverContractingParabolic p
local notation "K" => R.coverMaximalCompact p
local notation "W" => P.oppositePair.nilradicalLieSpace
local notation "d" => P.coverOppositeChartDensity p hp hP
local notation "ω" => P.coverOppositeCoordinateWeight p hp hP

private theorem oppositePair_oppositePair : P.oppositePair.oppositePair = P := by
  cases P
  simp [oppositePair]

variable [LocallyCompactSpace (P.coverContractingParabolic p)]

private def splitInParabolic (X : P.splitPart) : H :=
  ⟨P.coverA p X, P.coverA_mem_coverContractingParabolic p hp X⟩

include hP in
private theorem modularCharacter_eq_one_of_mem_coverN (u : P.coverN p) :
    modularCharacter (⟨(u : E), P.coverN_le_coverContractingParabolic p hp u.property⟩ : H) =
      1 := by
  let P' := P.oppositePair
  have hW : P'.oppositePair.nilradicalLieSpace = P.nilradicalLieSpace := by
    rw [show P'.oppositePair = P from P.oppositePair_oppositePair]
  obtain ⟨Z, hZ⟩ := (P.mem_coverN_iff_exists_coverExp_of_minimal p hp hP).mp u.property
  let Y : P'.oppositePair.nilradicalLieSpace := ⟨(Z : R.lieAlgebra), hW.symm ▸ Z.property⟩
  let b : H := ⟨(u : E), P.coverN_le_coverContractingParabolic p hp u.property⟩
  let a (s : ℝ) : H := P.splitInParabolic p hp (s • P'.regularElement)
  let f (s : ℝ) : H := a s * b * (a s)⁻¹
  have hf (s : ℝ) : (f s : E) = R.coverExp p (P'.oppositeDilation s Y : R.lieAlgebra) := by
    rw [P'.coverExp_oppositeDilation p hp, show R.coverExp p (Y : R.lieAlgebra) = u from hZ]
    rfl
  obtain ⟨C, _, δ, hδ, hD⟩ := P'.exists_norm_oppositeDilation_le
  have hY : Tendsto (fun s : ℝ => P'.oppositeDilation s Y) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop (0 : ℝ)).mono fun s hs => hD s hs Y) ?_
    have htime : Tendsto (fun s : ℝ => -s * δ) atTop atBot := by
      simpa only [id_eq, neg_mul, mul_comm, mul_neg] using
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hδ))
    have hlim := Real.tendsto_exp_atBot.comp htime
    simpa only [Function.comp_apply, mul_zero, zero_mul] using (hlim.const_mul C).mul_const ‖Y‖
  have hE : Tendsto (fun s : ℝ => (f s : E)) atTop (𝓝 1) := by
    simp only [hf]
    have hlim := (((R.continuous_coverExp p hp).comp continuous_subtype_val).continuousAt
      (x := (0 : P'.oppositePair.nilradicalLieSpace))).tendsto.comp hY
    simpa only [Function.comp_def, Submodule.coe_zero, R.coverExp_zero p hp] using hlim
  have hH : Tendsto f atTop (𝓝 (1 : H)) := tendsto_subtype_rng.mpr hE
  have hchar := (continuous_modularCharacter_of_locallyCompact (G := H)).continuousAt.tendsto.comp hH
  have hpoint (s : ℝ) : modularCharacter (f s) = modularCharacter b := by
    dsimp only [f]
    rw [map_mul, map_mul, mul_comm (modularCharacter (a s)), mul_assoc, ← map_mul,
      mul_inv_cancel, map_one, mul_one]
  have hc : Tendsto (fun _ : ℝ => modularCharacter b) atTop (𝓝 (1 : ℝ≥0)) := by
    simpa only [Function.comp_def, hpoint, map_one] using hchar
  exact tendsto_nhds_unique tendsto_const_nhds hc

/-- The logarithm of the parabolic modular character on the lifted split group,
viewed as a continuous real-linear form. -/
def coverSplitLogModularCharacter : P.splitPart →L[ℝ] ℝ := by
  let c (X : P.splitPart) : ℝ := modularCharacter (P.splitInParabolic p hp X)
  have hcpos (X : P.splitPart) : 0 < c X :=
    modularCharacterFun_pos (P.splitInParabolic p hp X)
  have hc0 : c 0 = 1 := by
    have h : P.splitInParabolic p hp 0 = 1 := Subtype.ext (P.coverA_zero p hp)
    simp [c, h]
  have hcadd (X Y : P.splitPart) : c (X + Y) = c X * c Y := by
    have h : P.splitInParabolic p hp (X + Y) =
        P.splitInParabolic p hp X * P.splitInParabolic p hp Y :=
      Subtype.ext (P.coverA_add p hp X Y)
    simp [c, h]
  have hcont : Continuous c :=
    NNReal.continuous_coe.comp (continuous_modularCharacter_of_locallyCompact.comp
      (((R.continuous_coverExp p hp).comp
        P.splitLieInclusion.continuous_of_finiteDimensional).subtype_mk _))
  let logC : P.splitPart →+ ℝ :=
    { toFun := Real.log ∘ c
      map_zero' := by simp [hc0]
      map_add' := fun X Y => by
        change Real.log (c (X + Y)) = Real.log (c X) + Real.log (c Y)
        rw [hcadd, Real.log_mul (hcpos X).ne' (hcpos Y).ne'] }
  exact logC.toRealLinearMap (hcont.log fun X => (hcpos X).ne')

/-- The chart density is the exponential of the split logarithmic modular character of
the compact-first split coordinate. -/
theorem coverOppositeChartDensity_eq_exp (Y : W) :
    d Y = ENNReal.ofReal (Real.exp (P.coverSplitLogModularCharacter p hp
      (P.coverSplitCoordinate p hp hP (R.coverExp p (Y : R.lieAlgebra))))) := by
  have hℓ (X : P.splitPart) : Real.exp (P.coverSplitLogModularCharacter p hp X) =
      (modularCharacter (P.splitInParabolic p hp X) : ℝ) :=
    Real.exp_log (modularCharacterFun_pos _)
  obtain ⟨k, X, u, hg⟩ := P.exists_coverKAN p hp hP (R.coverExp p (Y : R.lieAlgebra))
  let b : H := ⟨(u : E), P.coverN_le_coverContractingParabolic p hp u.property⟩
  let a := P.splitInParabolic p hp X
  have hK : IsCompact (K : Set E) :=
    hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact
  have hfact : (R.coverExp p (Y : R.lieAlgebra))⁻¹ = (((a * b)⁻¹ : H) : E) * (k⁻¹ : K) := by
    change (R.coverExp p (Y : R.lieAlgebra))⁻¹ =
      (P.coverA p X * (u : E))⁻¹ * (k : E)⁻¹
    rw [hg, mul_assoc, mul_inv_rev]
  unfold coverOppositeChartDensity
  rw [hfact, iwasawaModularFactor_mul _ (P.isClosed_coverContractingParabolic p hp) hK,
    hg, P.coverSplitCoordinate_coverKAN p hp hP, hℓ]
  have hc' : (modularCharacter ((a * b)⁻¹) : ℝ≥0∞) = (modularCharacter a⁻¹ : ℝ≥0∞) := by
    have hb : modularCharacter b = 1 := P.modularCharacter_eq_one_of_mem_coverN p hp hP u
    have hb' : modularCharacter b⁻¹ = 1 := by
      calc
        _ = modularCharacter b⁻¹ * modularCharacter b := by rw [hb, mul_one]
        _ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    rw [mul_inv_rev, map_mul, hb', one_mul]
  rw [hc']
  change (modularCharacter a⁻¹ : ℝ≥0∞)⁻¹ = ENNReal.ofReal (modularCharacter a : ℝ)
  rw [ENNReal.ofReal_coe_nnreal]
  have ha0 : (modularCharacter a⁻¹ : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (modularCharacterFun_pos a⁻¹).ne'
  apply (ENNReal.mul_right_inj ha0 ENNReal.coe_ne_top).mp
  rw [ENNReal.mul_inv_cancel ha0 ENNReal.coe_ne_top, ← ENNReal.coe_mul, ← map_mul,
    inv_mul_cancel, map_one, ENNReal.coe_one]

/-- The real density of the modular measure has polynomial growth in logarithmic coordinates. -/
theorem exists_coverOppositeChartDensity_toReal_le :
    ∃ C ≥ (1 : ℝ), ∃ n : ℕ, ∀ Y : W, (d Y).toReal ≤ C * (1 + ‖Y‖) ^ n := by
  let L := Complex.ofRealCLM.comp (P.coverSplitLogModularCharacter p hp)
  obtain ⟨C, hC, n, hbound⟩ :=
    P.exists_norm_exp_coverSplitCoordinate_opposite_le p hp hP ‖L‖
  refine ⟨C, hC, n, fun Y => ?_⟩
  rw [P.coverOppositeChartDensity_eq_exp p hp hP, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  simpa only [coverOppositeParameterFactor, L, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, Complex.norm_exp, Complex.ofReal_re] using hbound L le_rfl Y

variable [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace (P.CoverCompactQuotient p)] [BorelSpace (P.CoverCompactQuotient p)]
  [MeasurableSpace P.oppositePair.nilradicalLieSpace] [BorelSpace P.oppositePair.nilradicalLieSpace]
  (μ : Measure (R.coverMaximalCompact p))

local notation "ν" => P.coverOppositeChartMeasure p hp hP μ
local notation "Λ" => P.coverOppositeModularMeasure p hp hP μ

instance instIsLocallyFiniteMeasureCoverOppositeModularMeasure [IsFiniteMeasure μ] :
    IsLocallyFiniteMeasure Λ := by
  constructor
  intro Y
  obtain ⟨b, hb, htop⟩ := exists_between (P.coverOppositeChartDensity_ne_top p hp hP Y).lt_top
  have hU : IsOpen (d ⁻¹' Iio b) :=
    isOpen_Iio.preimage (P.continuous_coverOppositeChartDensity p hp hP)
  refine ⟨_, hU.mem_nhds hb, ?_⟩
  rw [coverOppositeModularMeasure, withDensity_apply _ hU.measurableSet]
  calc
    _ ≤ ∫⁻ _ in d ⁻¹' Iio b, b ∂ν := by
      apply lintegral_mono_ae
      exact (ae_restrict_mem hU.measurableSet).mono fun _ h => le_of_lt h
    _ = b * ν (d ⁻¹' Iio b) := by rw [lintegral_const, Measure.restrict_apply_univ]
    _ < ⊤ := ENNReal.mul_lt_top htop (measure_lt_top _ _)

instance instIsOpenPosMeasureCoverOppositeModularMeasure [Measure.IsOpenPosMeasure μ] :
    Measure.IsOpenPosMeasure Λ := by
  constructor
  intro S hS hne
  have hAC : ν ≪ Λ := withDensity_absolutelyContinuous'
    (P.continuous_coverOppositeChartDensity p hp hP).measurable.aemeasurable
    (Eventually.of_forall (P.coverOppositeChartDensity_ne_zero p hp hP))
  exact fun h => hS.measure_ne_zero ν hne (hAC h)

/-- Every polynomial in the opposite logarithmic norm has an integrable envelope
for the modular chart measure after multiplication by a suitable power of the weight. -/
theorem exists_integrable_pow_mul_coverOppositeCoordinateWeight_pow_modular
    [IsFiniteMeasure μ] (m : ℕ) :
    ∃ N : ℕ, Integrable (fun Y : W => (1 + ‖Y‖) ^ m * ω Y ^ N) Λ := by
  obtain ⟨C, hC, n, hd⟩ := P.exists_coverOppositeChartDensity_toReal_le p hp hP
  obtain ⟨N, hN⟩ := P.exists_integrable_pow_mul_coverOppositeCoordinateWeight_pow p hp hP μ (n + m)
  have hdmeas := (P.continuous_coverOppositeChartDensity p hp hP).measurable
  refine ⟨N, (integrable_withDensity_iff_integrable_smul' hdmeas (Eventually.of_forall
    fun Y => (P.coverOppositeChartDensity_ne_top p hp hP Y).lt_top)).mpr ?_⟩
  refine (hN.const_mul C).mono' ?_ (Eventually.of_forall fun Y => ?_)
  · exact (hdmeas.ennreal_toReal.smul ((((continuous_const.add continuous_norm).pow m).mul
      ((P.continuous_coverOppositeCoordinateWeight p hp hP).pow N)).measurable)).aestronglyMeasurable
  · have hω := (P.coverOppositeCoordinateWeight_mem_Icc p hp hP Y).1
    have hpos : 0 ≤ (d Y).toReal * ((1 + ‖Y‖) ^ m * ω Y ^ N) :=
      mul_nonneg ENNReal.toReal_nonneg (by positivity)
    rw [smul_eq_mul, Real.norm_of_nonneg hpos]
    calc
      _ ≤ C * (1 + ‖Y‖) ^ n * ((1 + ‖Y‖) ^ m * ω Y ^ N) :=
        mul_le_mul_of_nonneg_right (hd Y) (by positivity)
      _ = _ := by rw [pow_add]; ring

end Langlands.RealReductive.ParabolicPair
