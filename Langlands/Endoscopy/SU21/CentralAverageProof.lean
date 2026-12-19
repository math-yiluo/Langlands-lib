import Langlands.Endoscopy.SU21.CentralAverage
import Langlands.Endoscopy.SU21.BruhatProof
import Langlands.Endoscopy.SU21.Jacobian
import Langlands.Endoscopy.SU21.Jacquet
import Langlands.Endoscopy.TateRecoveryPadicZeta
import Langlands.HarmonicAnalysis.LinearHaarScaling
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalMinimalModulusDeterminant
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.OppositeUnipotentDisplacement
import Langlands.HarmonicAnalysis.UnitConjugation.SelfDualPi
import Langlands.Representation.Plancherel.FieldUnitsTopologyProof
import Langlands.Endoscopy.SU21.JacobianProof
import Langlands.Endoscopy.SU21.JacquetProof
import Langlands.Endoscopy.SU21.TraceConvergenceProof

/-!
# The open-cell formula for an intertwined test section and its central average

This module proves `Langlands.Endoscopy.SU21.CentralAverageStatement`, the two formulas before
Lemma 2.7.2 in the proof of Proposition 2.7.4 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§2.7, printed pp. 61–62.

The open-cell value of the intertwined section is an integral over `E × E₀`. The substitution
`substPair` with its Jacobian (`JacobianStatement`) turns it into an integral over `Eˣ × E₀`
against `d^×x dy`, and the Bruhat decomposition (`BruhatStatement`) rewrites the integrand as
`d` times the transformed kernel. Absolute convergence comes from `JacquetStatement`. On the
smaller strip, Tate's integral converges by a sum over shells, the line integral converges by
`TraceConvergenceStatement`, and Fubini's theorem separates the central average.
-/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis Langlands.GroupScheme.SU3Root
open scoped NNReal ENNReal Topology

namespace Langlands.Endoscopy.SU21.CentralAverageAux

universe u v

section Norm

variable (F : Type u) (E : Type v)
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]

/-- The residue-normalized absolute value of `E` is that of `F` composed with the norm. -/
theorem absE_eq_absF_norm (z : Eˣ) :
    LocalField.residueNormalizedAbsoluteValue E (z : E) =
      LocalField.residueNormalizedAbsoluteValue F (Algebra.norm F (z : E)) := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have h1 := map_mul_left_addHaar (F := E) μ z
  have h2 := map_mul_left_addHaar_algebra (F := F) μ z
  obtain ⟨K, hK, hK0⟩ := exists_compact_mem_nhds (0 : E)
  have hpos : μ K ≠ 0 := (Measure.measure_pos_of_mem_nhds μ hK0).ne'
  have htop : μ K ≠ ∞ := hK.measure_lt_top.ne
  have hK' := congrArg (fun ν : Measure E => ν K) (h1.symm.trans h2)
  simp only [Measure.smul_apply] at hK'
  have hc := (ENNReal.mul_left_inj hpos htop).mp hK'
  rw [ENNReal.coe_inj, inv_inj] at hc
  have hE := HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue E z
  have hF := HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue F
    (Units.map (Algebra.norm F : E →* F) z)
  rw [← hE, hc, hF]
  rfl

variable [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]

/-- The Galois conjugation preserves the residue-normalized absolute value of `E`. -/
theorem absE_conjugation (z : E) :
    LocalField.residueNormalizedAbsoluteValue E (conjugation F E z) =
      LocalField.residueNormalizedAbsoluteValue E z := by
  by_cases hz : z = 0
  · rw [hz, map_zero]
  have hz' : conjugation F E z ≠ 0 := (map_ne_zero _).mpr hz
  have h1 := absE_eq_absF_norm F E (Units.mk0 _ hz')
  have h2 := absE_eq_absF_norm F E (Units.mk0 _ hz)
  simp only [Units.val_mk0] at h1 h2
  rw [h1, h2, Algebra.norm_eq_of_algEquiv]

end Norm

section Power

variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

theorem absE_pos (x : Eˣ) : 0 < LocalField.residueNormalizedAbsoluteValue E (x : E) :=
  AbsoluteValue.pos _ x.ne_zero

theorem absPower_mul (a b : Eˣ) (s : ℂ) :
    TateRecovery.absPower (a * b) s = TateRecovery.absPower a s * TateRecovery.absPower b s := by
  simp only [TateRecovery.absPower, Units.val_mul, map_mul]
  rw [Real.log_mul (absE_pos a).ne' (absE_pos b).ne', Complex.ofReal_add, mul_add,
    Complex.exp_add]

theorem absPower_ne_zero (a : Eˣ) (s : ℂ) : TateRecovery.absPower a s ≠ 0 :=
  Complex.exp_ne_zero _

theorem absPower_div (a b : Eˣ) (s : ℂ) :
    TateRecovery.absPower (a / b) s = TateRecovery.absPower a s / TateRecovery.absPower b s := by
  rw [eq_div_iff (absPower_ne_zero b s), ← absPower_mul, div_mul_cancel]

theorem absPower_add (a : Eˣ) (s t : ℂ) :
    TateRecovery.absPower a (s + t) = TateRecovery.absPower a s * TateRecovery.absPower a t := by
  simp only [TateRecovery.absPower, add_mul, Complex.exp_add]

theorem absPower_ofReal (a : Eˣ) (t : ℝ) :
    TateRecovery.absPower a t = ((LocalField.residueNormalizedAbsoluteValue E (a : E) ^ t : ℝ) : ℂ) := by
  rw [TateRecovery.absPower, Real.rpow_def_of_pos (absE_pos a), Complex.ofReal_exp]
  push_cast
  ring_nf

theorem norm_absPower (a : Eˣ) (s : ℂ) :
    ‖TateRecovery.absPower a s‖ = LocalField.residueNormalizedAbsoluteValue E (a : E) ^ s.re := by
  rw [TateRecovery.absPower, Complex.norm_exp, Real.rpow_def_of_pos (absE_pos a)]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring_nf

theorem continuous_absPower (s : ℂ) : Continuous fun u : Eˣ => TateRecovery.absPower u s := by
  have hq : Continuous fun u : Eˣ => LocalField.residueNormalizedAbsoluteValue E (u : E) :=
    (Plancherel.continuous_residueNormalizedAbsoluteValue E).comp Units.continuous_val
  exact Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (hq.log fun u => (absE_pos u).ne')))

theorem continuous_tateIntegrand {f : E → ℂ} (hf : Continuous f) (χ : Quasicharacter E) (s : ℂ) :
    Continuous (TateRecovery.tateIntegrand f χ s) :=
  ((hf.comp Units.continuous_val).mul (Units.continuous_val.comp (map_continuous χ))).mul
    (continuous_absPower s)

end Power

section Shells

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K]

/-- For `α > 0`, the function `|x|^(α - 1)` is integrable near `0` for additive Haar measure:
on the closed ball of radius `R` with the origin removed. -/
theorem integrableOn_rpow_ball (ν : Measure K) [ν.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α)
    {R : ℝ} (hR0 : 0 < R) :
    IntegrableOn (fun x : K => LocalField.residueNormalizedAbsoluteValue K x ^ (α - 1))
      {x | x ≠ 0 ∧ LocalField.residueNormalizedAbsoluteValue K x ≤ R} ν := by
  set absK := LocalField.residueNormalizedAbsoluteValue K with habsK
  set k : K → ℝ := fun x => absK x ^ (α - 1) with hk
  have hqc : Continuous absK := Plancherel.continuous_residueNormalizedAbsoluteValue K
  -- a scalar of absolute value `r < 1`
  set t := LocalField.uniformizer K with ht
  have ht0 : t ≠ 0 := LocalField.uniformizer_ne_zero K
  set r := absK t with hr
  have hr0 : 0 < r := AbsoluteValue.pos _ ht0
  have hr1 : r < 1 := by
    rw [hr, ht, habsK, LocalField.residueNormalizedAbsoluteValue_uniformizer, zpow_neg_one]
    have hq : (1 : ℝ) < LocalField.residueCardinality K := by
      exact_mod_cast LocalField.residueCardinality_gt_one K
    exact inv_lt_one_of_one_lt₀ hq
  -- balls and their Haar measures
  let D : ℕ → Set K := fun n => {x | absK x ≤ R * r ^ n}
  have hDc : ∀ n, IsCompact (D n) := fun n =>
    LocalField.isCompact_residueNormalizedAbsoluteValue_le K _
  have hDm : ∀ n, MeasurableSet (D n) := fun n =>
    (isClosed_le hqc continuous_const).measurableSet
  have hDfin : ∀ n, ν (D n) ≠ ∞ := fun n => (hDc n).measure_lt_top.ne
  have hDscale : ∀ n, ν.real (D n) = r ^ n * ν.real (D 0) := by
    intro n
    let T : Kˣ := Units.mk0 t ht0
    have hmap := map_mul_left_addHaar ν (T ^ n)⁻¹
    have hpre : (fun x => (((T ^ n)⁻¹ : Kˣ) : K) * x) ⁻¹' D 0 = D n := by
      ext x
      simp only [D, T, Set.mem_preimage, Set.mem_ofPred_eq, Units.val_inv_eq_inv_val,
        Units.val_pow_eq_pow_val, Units.val_mk0, map_mul, map_inv₀, map_pow, pow_zero, mul_one]
      rw [← hr, inv_mul_le_iff₀ (pow_pos hr0 n), mul_comm]
    have h := congrArg (fun μ : Measure K => μ (D 0)) hmap
    simp only [Measure.smul_apply] at h
    rw [Measure.map_apply (measurable_const_mul _) (hDm 0), hpre] at h
    have hT : ((distribHaarChar K (T ^ n)⁻¹ : ℝ≥0) : ℝ) = (r ^ n)⁻¹ := by
      rw [map_inv, map_pow, NNReal.coe_inv, NNReal.coe_pow,
        HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue]
      rfl
    rw [Measure.real, h, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
      NNReal.coe_inv, hT, inv_inv]
    rfl
  -- closed shells
  let S : ℕ → Set K := fun n => {x | R * r ^ (n + 1) ≤ absK x ∧ absK x ≤ R * r ^ n}
  have hSD : ∀ n, S n ⊆ D n := fun n x hx => hx.2
  have hSc : ∀ n, IsCompact (S n) := fun n =>
    (hDc n).of_isClosed_subset ((isClosed_le continuous_const hqc).inter
      (isClosed_le hqc continuous_const)) (hSD n)
  have hpos : ∀ n, ∀ x ∈ S n, 0 < absK x := fun n x hx =>
    lt_of_lt_of_le (mul_pos hR0 (pow_pos hr0 _)) hx.1
  have hint : ∀ n, IntegrableOn k (S n) ν := fun n =>
    (hqc.continuousOn.rpow_const fun x hx => Or.inl (hpos n x hx).ne').integrableOn_compact
      (hSc n)
  -- the integrand on a shell
  set M : ℕ → ℝ := fun n => (R * r ^ n) ^ α * (R * r ^ (n + 1))⁻¹ with hM
  have hkS : ∀ n, ∀ x ∈ S n, ‖k x‖ ≤ M n := by
    intro n x hx
    have hx0 := hpos n x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
    rw [Real.rpow_sub_one hx0.ne', div_eq_mul_inv]
    apply mul_le_mul (Real.rpow_le_rpow hx0.le hx.2 hα.le)
      ((inv_le_inv₀ hx0 (mul_pos hR0 (pow_pos hr0 _))).mpr hx.1) (inv_nonneg.mpr hx0.le)
      (Real.rpow_nonneg (mul_pos hR0 (pow_pos hr0 _)).le _)
  set ρ := r ^ α with hρ
  have hρ0 : 0 ≤ ρ := (Real.rpow_pos_of_pos hr0 _).le
  have hρ1 : ρ < 1 := Real.rpow_lt_one hr0.le hr1 hα
  have hbound : ∀ n : ℕ, ∫ x in S n, ‖k x‖ ∂ν ≤ (R ^ α * (R * r)⁻¹ * ν.real (D 0)) * ρ ^ n := by
    intro n
    have hSfin : ν (S n) < ∞ := (hSc n).measure_lt_top
    have h1 : ‖∫ x in S n, ‖k x‖ ∂ν‖ ≤ M n * ν.real (S n) := by
      apply norm_setIntegral_le_of_norm_le_const hSfin
      intro x hx
      rw [norm_norm]
      exact hkS n x hx
    have h2 : ν.real (S n) ≤ r ^ n * ν.real (D 0) := by
      rw [← hDscale n]
      exact measureReal_mono (hSD n) (hDfin n)
    have hM0 : 0 ≤ M n := mul_nonneg (Real.rpow_nonneg (mul_pos hR0 (pow_pos hr0 _)).le _)
      (inv_nonneg.mpr (mul_pos hR0 (pow_pos hr0 _)).le)
    have e1 : (R * r ^ n) ^ α = R ^ α * ρ ^ n := by
      rw [Real.mul_rpow hR0.le (pow_pos hr0 _).le, hρ, ← Real.rpow_natCast,
        ← Real.rpow_mul hr0.le, mul_comm (n : ℝ) α, Real.rpow_mul hr0.le, Real.rpow_natCast]
    calc ∫ x in S n, ‖k x‖ ∂ν ≤ ‖∫ x in S n, ‖k x‖ ∂ν‖ := Real.le_norm_self _
      _ ≤ M n * ν.real (S n) := h1
      _ ≤ M n * (r ^ n * ν.real (D 0)) := mul_le_mul_of_nonneg_left h2 hM0
      _ = (R ^ α * (R * r)⁻¹ * ν.real (D 0)) * ρ ^ n := by
          simp only [hM, e1]
          have hrn : r ^ n ≠ 0 := (pow_pos hr0 n).ne'
          field_simp
          ring
  have hsum : Summable fun n : ℕ => ∫ x in S n, ‖k x‖ ∂ν :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _) hbound
      ((summable_geometric_of_lt_one hρ0 hρ1).mul_left _)
  have hU : IntegrableOn k (⋃ n, S n) ν := integrableOn_iUnion_of_summable_integral_norm hint hsum
  refine hU.mono_set ?_
  rintro x ⟨hx0, hxR⟩
  have hqx : 0 < absK x := AbsoluteValue.pos _ hx0
  have hex : ∃ m : ℕ, R * r ^ m ≤ absK x := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hqx hR0) hr1
    exact ⟨m, ((lt_div_iff₀' hR0).mp hm).le⟩
  classical
  rcases hm : Nat.find hex with _ | m
  · have h0 := Nat.find_spec hex
    rw [hm, pow_zero, mul_one] at h0
    refine Set.mem_iUnion.mpr ⟨0, ?_, ?_⟩
    · rw [zero_add, pow_one]
      exact le_trans (mul_le_of_le_one_right hR0.le hr1.le) h0
    · rw [pow_zero, mul_one]
      exact hxR
  · have h1 := Nat.find_spec hex
    have h2 := Nat.find_min hex (show m < Nat.find hex by omega)
    rw [hm] at h1
    exact Set.mem_iUnion.mpr ⟨m, h1, (not_le.mp h2).le⟩

end Shells

section Tate

variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Eˣ] [BorelSpace Eˣ]

/-- Tate's local integral of a translated Schwartz–Bruhat function against a unitary character
converges absolutely for `Re s > 0`. -/
theorem integrable_tateIntegrand_translate (dx : AdditiveHaarMeasure E) (φ : SchwartzBruhat E)
    (b : E) (χ : Quasicharacter E) (hχ : ∀ a, ‖(χ a : ℂ)‖ = 1) {s : ℂ} (hs : 0 < s.re) :
    Integrable (TateRecovery.tateIntegrand (TateRecovery.translate φ b) χ s)
      (TateRecovery.multiplicativeMeasure dx) := by
  classical
  set q := LocalField.residueNormalizedAbsoluteValue E with hq
  have hqc : Continuous q := Plancherel.continuous_residueNormalizedAbsoluteValue E
  have hφc : Continuous (TateRecovery.translate φ b) :=
    (SchwartzBruhat.continuous φ).comp (continuous_id.add continuous_const)
  set g : E → ℂ := Function.extend (Units.val : Eˣ → E)
    (TateRecovery.tateIntegrand (TateRecovery.translate φ b) χ (s - 1)) 0 with hgdef
  have hg : ∀ x : Eˣ, g x = TateRecovery.tateIntegrand (TateRecovery.translate φ b) χ (s - 1) x :=
    fun x => (Units.val_injective (α := E)).extend_apply _ _ x
  have hg0 : g 0 = 0 := by
    rw [hgdef, Function.extend_apply']
    · rfl
    · rintro ⟨a, ha⟩
      exact a.ne_zero ha
  refine ((TateRecovery.tateIntegral_to_additive dx _ χ s g hg0 hg).1).mpr ?_
  -- bounds on `φ`
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, ‖φ x‖ ≤ C :=
    (SchwartzBruhat.continuous φ).bounded_above_of_compact_support
      (SchwartzBruhat.hasCompactSupport φ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨M, hM⟩ := ((SchwartzBruhat.hasCompactSupport φ).image hqc).bddAbove
  set R := max (max M (q b)) 1 with hR
  have hR0 : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hsupp : ∀ x : E, φ (x + b) ≠ 0 → q x ≤ R := by
    intro x hx
    have h1 : q (x + b) ≤ M := hM ⟨x + b, subset_tsupport _ hx, rfl⟩
    have h2 := LocalField.residueNormalizedAbsoluteValue_add_le_max E (x + b) (-b)
    rw [add_neg_cancel_right, AbsoluteValue.map_neg] at h2
    exact h2.trans (max_le (h1.trans ((le_max_left _ _).trans (le_max_left _ _)))
      ((le_max_right _ _).trans (le_max_left _ _)))
  have hmeas : Measurable g := by
    exact (IsOpenUnits.isOpenEmbedding_unitsVal (M := E)).measurableEmbedding.measurable_extend
      (continuous_tateIntegrand hφc χ (s - 1)).measurable measurable_const
  set P : Set E := {x | x ≠ 0 ∧ q x ≤ R} with hP
  have hPm : MeasurableSet P :=
    (measurableSet_singleton 0).compl.inter (isClosed_le hqc continuous_const).measurableSet
  have hdom : Integrable (fun x => C * P.indicator (fun x => q x ^ (s.re - 1)) x) dx.measure :=
    ((integrableOn_rpow_ball dx.measure hs hR0).integrable_indicator hPm).const_mul C
  have hind0 : ∀ x, 0 ≤ P.indicator (fun x => q x ^ (s.re - 1)) x :=
    Set.indicator_nonneg fun x _ => Real.rpow_nonneg (AbsoluteValue.nonneg _ _) _
  refine hdom.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x = 0
  · rw [hx, hg0, norm_zero]
    exact mul_nonneg hC0 (hind0 _)
  have hgx : g x = TateRecovery.tateIntegrand (TateRecovery.translate φ b) χ (s - 1)
      (Units.mk0 x hx) := by
    rw [← hg]
    rfl
  rw [hgx, TateRecovery.tateIntegrand, norm_mul, norm_mul, hχ, mul_one, norm_absPower,
    Units.val_mk0, Complex.sub_re, Complex.one_re]
  change ‖φ (x + b)‖ * _ ≤ _
  by_cases hφx : φ (x + b) = 0
  · rw [hφx, norm_zero, zero_mul]
    exact mul_nonneg hC0 (hind0 _)
  rw [Set.indicator_of_mem (show x ∈ P from ⟨hx, hsupp x hφx⟩)]
  exact mul_le_mul_of_nonneg_right (hC _) (Real.rpow_nonneg (AbsoluteValue.nonneg _ _) _)

end Tate

section Scalar

variable {F : Type u} {E : Type v}
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F E] [IsModuleTopology F E] in
theorem continuous_shiftUnit' : Continuous (shiftUnit : TraceZero F E → Eˣ) := by
  have h1 : Continuous fun y : TraceZero F E => (1 : E) + y.val :=
    continuous_const.add continuous_subtype_val
  refine Units.continuous_iff.mpr ⟨h1, ?_⟩
  have h : (fun y : TraceZero F E => (((shiftUnit y)⁻¹ : Eˣ) : E)) =
      fun y => ((1 : E) + y.val)⁻¹ := by
    funext y
    rw [Units.val_inv_eq_inv_val]
    rfl
  rw [h]
  exact h1.inv₀ fun y => (shiftUnit y).ne_zero

omit [CharZero E] in
theorem absPower_barUnit (a : Eˣ) (s : ℂ) :
    TateRecovery.absPower (barUnit (fieldInvolution F E) a) s = TateRecovery.absPower a s := by
  simp only [TateRecovery.absPower, barUnit_val]
  rw [show (fieldInvolution F E).bar (a : E) = conjugation F E (a : E) from rfl,
    absE_conjugation F E]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [FiniteDimensional F E] [IsModuleTopology F E] in
theorem barUnit_two :
    barUnit (fieldInvolution F E) (Units.mk0 (2 : E) two_ne_zero) = Units.mk0 2 two_ne_zero := by
  ext
  rw [barUnit_val, Units.val_mk0]
  exact map_ofNat (conjugation F E) 2

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [FiniteDimensional F E] [IsModuleTopology F E] in
/-- The ratio of the final torus coordinate is that of `z = 1 + y`. -/
theorem ratio_finalTorus (x : Eˣ) (y : TraceZero F E) :
    ratio F (finalTorus x y) = ratio F (shiftUnit y) := by
  apply Subtype.ext
  change finalTorus x y / barUnit (fieldInvolution F E) (finalTorus x y) =
    shiftUnit y / barUnit (fieldInvolution F E) (shiftUnit y)
  rw [finalTorus, map_div, map_mul, map_mul, barUnit_barUnit, barUnit_two]
  ext
  simp only [Units.val_div_eq_div_val, Units.val_mul, Units.val_mk0]
  have hx := x.ne_zero
  have hbx := (barUnit (fieldInvolution F E) x).ne_zero
  have hz := (shiftUnit (F := F) y).ne_zero
  have hbz := (barUnit (fieldInvolution F E) (shiftUnit (F := F) y)).ne_zero
  field_simp

/-- The Jacobian density times the torus factor of the induced law is the product of the
Tate factor at `x`, the line factor at `z = 1 + y` and the constant `d`. -/
theorem scalar_identity (χ : Quasicharacter E) (μ : ContinuousMonoidHom (normOne F E) ℂˣ)
    (s : ℂ) (x : Eˣ) (y : TraceZero F E) :
    ((Real.sqrt (LocalField.residueNormalizedAbsoluteValue E 2) ^ 3 *
        (LocalField.residueNormalizedAbsoluteValue E ((x * shiftUnit y : Eˣ) : E) ^ 2)⁻¹ : ℝ) : ℂ) *
        ((χ (finalTorus x y) : ℂ) * (μ ((ratio F (finalTorus x y))⁻¹) : ℂ) *
          TateRecovery.absPower (finalTorus x y) (s + 1)) =
      ((χ (Units.mk0 (2 : E) two_ne_zero) : ℂ)⁻¹ *
          TateRecovery.absPower (Units.mk0 (2 : E) two_ne_zero) (1 / 2 - s)) *
        ((normLift F χ x : ℂ) * TateRecovery.absPower x (2 * s) *
          ((inducingChar χ μ (shiftUnit y) : ℂ) * TateRecovery.absPower (shiftUnit y) (s - 1))) := by
  set two : Eˣ := Units.mk0 2 two_ne_zero with htwo
  set q := LocalField.residueNormalizedAbsoluteValue E with hq
  set z : Eˣ := shiftUnit y with hz
  set bx : Eˣ := barUnit (fieldInvolution F E) x with hbx
  have hq2 : q 2 = q (two : E) := by simp [two]
  have hreal : Real.sqrt (q 2) ^ 3 * (q ((x * z : Eˣ) : E) ^ 2)⁻¹ =
      q (two : E) ^ (3 / 2 : ℝ) * q (x : E) ^ (-2 : ℝ) * q (z : E) ^ (-2 : ℝ) := by
    rw [hq2, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (absE_pos two).le,
      Units.val_mul, map_mul, mul_pow, mul_inv, Real.rpow_neg (absE_pos x).le,
      Real.rpow_neg (absE_pos z).le]
    norm_num
    ring
  have hreal' : ((Real.sqrt (q 2) ^ 3 * (q ((x * z : Eˣ) : E) ^ 2)⁻¹ : ℝ) : ℂ) =
      TateRecovery.absPower two (3 / 2) * TateRecovery.absPower x (-2) *
        TateRecovery.absPower z (-2) := by
    rw [hreal, Complex.ofReal_mul, Complex.ofReal_mul, ← absPower_ofReal, ← absPower_ofReal,
      ← absPower_ofReal]
    push_cast
    ring_nf
  have hT : finalTorus x y = x * bx * z / two := rfl
  have hχT : (χ (finalTorus x y) : ℂ) = (χ x : ℂ) * (χ bx : ℂ) * (χ z : ℂ) / (χ two : ℂ) := by
    rw [hT, map_div, map_mul, map_mul, Units.val_div_eq_div_val, Units.val_mul, Units.val_mul]
  have hμT : (μ ((ratio F (finalTorus x y))⁻¹) : ℂ) = (μ (ratio F z) : ℂ)⁻¹ := by
    rw [ratio_finalTorus, map_inv, Units.val_inv_eq_inv_val]
  have hAT : TateRecovery.absPower (finalTorus x y) (s + 1) =
      TateRecovery.absPower x (s + 1) * TateRecovery.absPower x (s + 1) *
        TateRecovery.absPower z (s + 1) / TateRecovery.absPower two (s + 1) := by
    rw [hT, absPower_div, absPower_mul, absPower_mul, hbx, absPower_barUnit]
  have hN : (normLift F χ x : ℂ) = (χ x : ℂ) * (χ bx : ℂ) := by
    show ((χ (x * barUnit (fieldInvolution F E) x) : ℂˣ) : ℂ) = _
    rw [map_mul, Units.val_mul]
  have hI : (inducingChar χ μ z : ℂ) = (χ z : ℂ) * (μ (ratio F z) : ℂ)⁻¹ := by
    show ((χ z * (μ (ratio F z))⁻¹ : ℂˣ) : ℂ) = _
    rw [Units.val_mul, Units.val_inv_eq_inv_val]
  have hx2 : TateRecovery.absPower x (2 * s) = TateRecovery.absPower x (-2) *
      TateRecovery.absPower x (s + 1) * TateRecovery.absPower x (s + 1) := by
    rw [← absPower_add, ← absPower_add]
    congr 1
    ring
  have hz2 : TateRecovery.absPower z (s - 1) = TateRecovery.absPower z (-2) *
      TateRecovery.absPower z (s + 1) := by
    rw [← absPower_add]
    congr 1
    ring
  have h22 : TateRecovery.absPower two (1 / 2 - s) = TateRecovery.absPower two (3 / 2) /
      TateRecovery.absPower two (s + 1) := by
    rw [eq_div_iff (absPower_ne_zero _ _), ← absPower_add]
    congr 1
    ring
  have hχ2 : (χ two : ℂ) ≠ 0 := (χ two).ne_zero
  have hA2 : TateRecovery.absPower two (s + 1) ≠ 0 := absPower_ne_zero _ _
  have hμz : (μ (ratio F z) : ℂ) ≠ 0 := (μ (ratio F z)).ne_zero
  rw [hreal', hχT, hμT, hAT, hN, hI, hx2, hz2, h22]
  field_simp

end Scalar

section Group

variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] [CharZero E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

/-- The integrand of the intertwining integral at `w⁻¹ n(b,c)`, after the two substitutions,
as a torus factor times the tensor data. -/
theorem cell_substPair {s : ℂ} {χ : Quasicharacter E} {μ : ContinuousMonoidHom (normOne F E) ℂˣ}
    {φ : SchwartzBruhat E} {h : SchwartzBruhat (TraceZero F E)} {f : group F E → ℂ}
    (hf : IsTestSection s χ μ φ h f) (b : E) (c : TraceZero F E) (x : Eˣ) (y : TraceZero F E) :
    Function.uncurry (cell f ((w F E)⁻¹ * n b c * 1)) (substPair (x, y)) =
      (χ (finalTorus x y) : ℂ) * (μ ((ratio F (finalTorus x y))⁻¹) : ℂ) *
        TateRecovery.absPower (finalTorus x y) (s + 1) *
        (φ ((x : E) + b) * h (c - scaleLine x y + skew F (x : E) b)) := by
  obtain ⟨hfI, hfc⟩ := hf
  have hB := bruhat F E x y
  dsimp only at hB
  obtain ⟨-, -, h3, h4, h5⟩ := hB
  have hB' := bruhat F E (substUnit x y) (scaleLine (substUnit x y) y)
  dsimp only at hB'
  obtain ⟨h1', ⟨b0, c0, -, h2'⟩, -⟩ := hB'
  rw [h4] at h2'
  have hY := Subtype.ext (h1'.trans (h5.trans (neg_val (scaleLine x y)).symm))
  rw [hY, h3] at h2'
  change f ((w F E)⁻¹ * n ((substUnit x y : Eˣ) : E) (scaleLine (substUnit x y) y) *
    ((w F E)⁻¹ * n b c * 1)) = _
  have hg : (w F E)⁻¹ * n ((substUnit x y : Eˣ) : E) (scaleLine (substUnit x y) y) *
      ((w F E)⁻¹ * n b c * 1) =
      m F E (finalTorus x y) * n b0 c0 *
        ((w F E)⁻¹ * n ((x : E) + b) (c - scaleLine x y + skew F (x : E) b) * 1) := by
    have e1 : n (x : E) (-scaleLine x y) * n b c =
        n ((x : E) + b) (c - scaleLine x y + skew F (x : E) b) := by
      rw [n_mul]
      congr 1
      abel
    rw [← e1, mul_one, mul_one]
    simp only [← mul_assoc]
    rw [h2']
  have hc := hfc ((x : E) + b) (c - scaleLine x y + skew F (x : E) b)
  simp only [cell] at hc
  rw [hg, hfI.2, hc]
  where neg_val (a : TraceZero F E) : (-a).val = -a.val := rfl

end Group

section Main

open TateRecovery

/-- The central average formula for fixed measures and data, for any Borel measurable structure
on `Eˣ`, from the Jacobian of the substitution, the Jacquet integral statements and the convergence
of the line integral. -/
theorem centralAverage_aux (F : Type u) (E : Type v)
    [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [FiniteDimensional F E] [IsModuleTopology F E]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E]
    [mE : MeasurableSpace Eˣ] [hBE : BorelSpace Eˣ]
    (dx : AdditiveHaarMeasure E) (dy : AdditiveHaarMeasure (TraceZero F E))
    (hJm2 : Measurable (substPair (F := F) (E := E)))
    (hJmap : (((multiplicativeMeasure dx).prod dy.measure).withDensity (fun p => ENNReal.ofReal
      (Real.sqrt (LocalField.residueNormalizedAbsoluteValue E 2) ^ 3 *
        (LocalField.residueNormalizedAbsoluteValue E ((p.1 * shiftUnit p.2 : Eˣ) : E) ^ 2)⁻¹))).map
      substPair = dx.measure.prod dy.measure)
    (hQ : JacquetStatement F E) (hT : TraceConvergenceStatement F E)
    (χ : Quasicharacter E) (μ : ContinuousMonoidHom (normOne F E) ℂˣ)
    (hχ : ∀ a, ‖(χ a : ℂ)‖ = 1) (hμ : ∀ a, ‖(μ a : ℂ)‖ = 1) (s : ℂ) (hs : 0 < s.re)
    (φ : SchwartzBruhat E) (h : SchwartzBruhat (TraceZero F E)) (f : group F E → ℂ)
    (hf : IsTestSection s χ μ φ h f) (b : E) :
    let two : Eˣ := Units.mk0 2 two_ne_zero
    let d := (χ two : ℂ)⁻¹ * TateRecovery.absPower two (1 / 2 - s)
    let K := transformedKernel s χ μ φ h b
    let ν := (TateRecovery.multiplicativeMeasure dx).prod dy.measure
    let j := cell (intertwine dx dy f) 1 b
    (∀ c, Integrable (K c) ν ∧ j c = d * ∫ p, K c p ∂ν) ∧
    (s.re < 1 / 2 → Integrable (Function.uncurry K) (dy.measure.prod ν) ∧
      Integrable j dy.measure ∧
      (∫ c, j c ∂dy.measure) = d * (∫ c, h c ∂dy.measure) *
        lineIntegral dy (inducingChar χ μ) s *
        ∫ x, TateRecovery.tateIntegrand (TateRecovery.translate φ b) (normLift F χ) (2 * s) x
          ∂TateRecovery.multiplicativeMeasure dx) := by
  intro two d K ν j
  have := GeneralLocalField.secondCountableTopology E
  have : SecondCountableTopology (TraceZero F E) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have hcl : IsClosed (Parameters.traceZero (fieldInvolution F E) : Set E) := by
    have hc : Continuous (Algebra.trace F E) :=
      IsModuleTopology.continuous_of_linearMap (Algebra.trace F E)
    have e : (Parameters.traceZero (fieldInvolution F E) : Set E) =
        {x | Algebra.trace F E x = 0} :=
      Set.ext fun x => mem_traceZero_iff F E x
    rw [e]
    exact isClosed_eq hc continuous_const
  have : LocallyCompactSpace (TraceZero F E) := hcl.locallyCompactSpace
  -- measure-theoretic instances
  have hemb : MeasurableEmbedding (Units.val : Eˣ → E) :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := E)).measurableEmbedding
  have : SigmaFinite (dx.measure.comap Units.val) :=
    UnitConjugation.sigmaFinite_comap_of_measurableEmbedding hemb dx.measure
  have : SFinite (multiplicativeMeasure dx) := by
    unfold multiplicativeMeasure
    infer_instance
  set q := LocalField.residueNormalizedAbsoluteValue E with hq
  have hqc : Continuous q := Plancherel.continuous_residueNormalizedAbsoluteValue E
  set ρ : Eˣ × TraceZero F E → ℝ≥0∞ := fun p => ENNReal.ofReal
    (Real.sqrt (q 2) ^ 3 * (q ((p.1 * shiftUnit p.2 : Eˣ) : E) ^ 2)⁻¹) with hρ
  have hρm : Measurable ρ := by
    apply Measurable.ennreal_ofReal
    apply Continuous.measurable
    refine continuous_const.mul (Continuous.inv₀ ?_ fun p => ?_)
    · exact ((hqc.comp Units.continuous_val).comp
        (continuous_fst.mul (continuous_shiftUnit'.comp continuous_snd))).pow 2
    · exact pow_ne_zero _ (absE_pos _).ne'
  have hρfin : ∀ᵐ p ∂ν, ρ p < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hd0 : d ≠ 0 := mul_ne_zero (inv_ne_zero (χ two).ne_zero) (absPower_ne_zero _ _)
  -- the integrand after the substitution
  have hker : ∀ c (p : Eˣ × TraceZero F E),
      (ρ p).toReal • Function.uncurry (cell f ((w F E)⁻¹ * n b c * 1)) (substPair p) =
        d * K c p := by
    rintro c ⟨x, y⟩
    have hsc := scalar_identity (F := F) χ μ s x y
    rw [hρ, ENNReal.toReal_ofReal (by positivity), cell_substPair hf b c x y, Complex.real_smul]
    simp only [K, d, two, transformedKernel, tateIntegrand, TateRecovery.translate, lineIntegrand]
    linear_combination (φ ((x : E) + b) * h (c - scaleLine x y + skew F (x : E) b)) * hsc
  -- Part 1
  have hpart1 : ∀ c, Integrable (K c) ν ∧ j c = d * ∫ p, K c p ∂ν := by
    intro c
    set G := Function.uncurry (cell f ((w F E)⁻¹ * n b c * 1)) with hG
    have hGint : Integrable G (dx.measure.prod dy.measure) :=
      ((hQ dx dy χ μ hχ hμ s).2 hs).1 f hf.1 _
    have hGint' := hGint
    rw [← hJmap] at hGint'
    have hGsub := (integrable_map_measure hGint'.1 hJm2.aemeasurable).mp hGint'
    rw [integrable_withDensity_iff_integrable_smul' hρm hρfin] at hGsub
    have hdK : Integrable (fun p => d * K c p) ν :=
      hGsub.congr (ae_of_all _ fun p => hker c p)
    refine ⟨?_, ?_⟩
    · have h1 := hdK.const_mul d⁻¹
      simp only [← mul_assoc, inv_mul_cancel₀ hd0, one_mul] at h1
      exact h1
    · have hj : j c = ∫ p, G p ∂(dx.measure.prod dy.measure) := by
        rw [integral_prod G hGint]
        rfl
      rw [hj, ← hJmap, integral_map hJm2.aemeasurable hGint'.1,
        integral_withDensity_eq_integral_toReal_smul hρm hρfin]
      exact (integral_congr_ae (ae_of_all _ fun p => hker c p)).trans (integral_const_mul d _)
  refine ⟨hpart1, fun hs2 => ?_⟩
  -- Part 2
  have hN : ∀ a, ‖(normLift F χ a : ℂ)‖ = 1 := fun a => hχ _
  have hI : ∀ a, ‖(inducingChar χ μ a : ℂ)‖ = 1 := by
    intro a
    show ‖((χ a * (μ (ratio F a))⁻¹ : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, hχ, hμ, inv_one, mul_one]
  have hTate := integrable_tateIntegrand_translate dx φ b (normLift F χ) hN (s := 2 * s)
    (by simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]; linarith)
  have hL := (hT dy (inducingChar χ μ) hI s hs2).1
  set A : Eˣ × TraceZero F E → ℂ := fun p =>
    tateIntegrand (TateRecovery.translate φ b) (normLift F χ) (2 * s) p.1 *
      lineIntegrand (inducingChar χ μ) s p.2 with hA
  have hAint : Integrable A ν := hTate.mul_prod hL
  set k : Eˣ × TraceZero F E → TraceZero F E := fun p =>
    scaleLine p.1 p.2 - skew F (p.1 : E) b with hk
  have hKA : ∀ c p, K c p = A p * h (c - k p) := by
    intro c p
    simp only [K, transformedKernel, A, k]
    congr 2
    abel_nf
  have hh : Integrable (h : TraceZero F E → ℂ) dy.measure :=
    (SchwartzBruhat.continuous h).integrable_of_hasCompactSupport
      (SchwartzBruhat.hasCompactSupport h)
  -- continuity of the kernel
  have hconj : Continuous (conjugation F E) :=
    IsModuleTopology.continuous_of_linearMap (conjugation F E).toLinearMap
  have hAc : Continuous A := by
    refine ((continuous_tateIntegrand ((SchwartzBruhat.continuous φ).comp
      (continuous_id.add continuous_const)) _ _).comp continuous_fst).mul ?_
    show Continuous fun p : Eˣ × TraceZero F E =>
      (inducingChar χ μ (shiftUnit p.2) : ℂ) * absPower (shiftUnit p.2) (s - 1)
    exact (Units.continuous_val.comp ((map_continuous _).comp
      (continuous_shiftUnit'.comp continuous_snd))).mul
      ((continuous_absPower _).comp (continuous_shiftUnit'.comp continuous_snd))
  have hkc : Continuous k := by
    have hx : Continuous fun p : Eˣ × TraceZero F E => ((p.1 : Eˣ) : E) :=
      Units.continuous_val.comp continuous_fst
    have hsl : Continuous fun p : Eˣ × TraceZero F E => scaleLine p.1 p.2 := by
      apply continuous_induced_rng.mpr
      show Continuous fun p : Eˣ × TraceZero F E =>
        ((p.1 : E) * conjugation F E (p.1 : E) / 2 * p.2.val)
      exact ((hx.mul (hconj.comp hx)).div_const 2).mul
        (continuous_subtype_val.comp continuous_snd)
    have hsk : Continuous fun p : Eˣ × TraceZero F E => skew F (p.1 : E) b := by
      apply continuous_induced_rng.mpr
      show Continuous fun p : Eˣ × TraceZero F E =>
        (((p.1 : E) * conjugation F E b - conjugation F E (p.1 : E) * b) / 2)
      exact ((hx.mul continuous_const).sub ((hconj.comp hx).mul continuous_const)).div_const 2
    exact hsl.sub hsk
  have hKc : Continuous (Function.uncurry K) := by
    have e : Function.uncurry K = fun r : TraceZero F E × (Eˣ × TraceZero F E) =>
        A r.2 * h (r.1 - k r.2) := funext fun r => hKA r.1 r.2
    rw [e]
    exact (hAc.comp continuous_snd).mul ((SchwartzBruhat.continuous h).comp
      (continuous_fst.sub (hkc.comp continuous_snd)))
  -- joint integrability
  have hK2 : Integrable (Function.uncurry K) (dy.measure.prod ν) := by
    rw [integrable_prod_iff' hKc.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun p => ?_, ?_⟩
    · have e : (fun c => Function.uncurry K (c, p)) = fun c => A p * h (c - k p) :=
        funext fun c => hKA c p
      rw [e]
      exact (hh.comp_sub_right (k p)).const_mul (A p)
    · refine (hAint.norm.mul_const (∫ c, ‖h c‖ ∂dy.measure)).congr (ae_of_all _ fun p => ?_)
      simp only [Function.uncurry_apply_pair, hKA, norm_mul]
      rw [integral_const_mul, integral_sub_right_eq_self (fun c => ‖h c‖) (k p)]
  have hjeq : j = fun c => d * ∫ p, K c p ∂ν := funext fun c => (hpart1 c).2
  refine ⟨hK2, ?_, ?_⟩
  · rw [hjeq]
    exact hK2.integral_prod_left.const_mul d
  · rw [hjeq]
    calc ∫ c, d * ∫ p, K c p ∂ν ∂dy.measure
        = d * ∫ c, ∫ p, K c p ∂ν ∂dy.measure := integral_const_mul d _
      _ = d * ∫ p, ∫ c, K c p ∂dy.measure ∂ν := by rw [integral_integral_swap hK2]
      _ = d * ∫ p, A p * ∫ c, h c ∂dy.measure ∂ν := by
          congr 1
          refine integral_congr_ae (ae_of_all _ fun p => ?_)
          simp only [hKA]
          rw [integral_const_mul, integral_sub_right_eq_self (fun c => h c) (k p)]
      _ = d * ((∫ p, A p ∂ν) * ∫ c, h c ∂dy.measure) := by rw [integral_mul_const]
      _ = _ := by
          rw [hA, integral_prod_mul]
          simp only [lineIntegral]
          ring

/-- The central average formula, assuming the Jacobian computation, the Jacquet integral
statements and the convergence of the line integral. -/
theorem centralAverage_of (F : Type u) (E : Type v)
    [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [FiniteDimensional F E] [IsModuleTopology F E]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E]
    (hJ : JacobianStatement F E) (hQ : JacquetStatement F E)
    (hT : TraceConvergenceStatement F E) : CentralAverageStatement F E := by
  intro dx dy χ μ hχ hμ s hs φ h f hf b
  have hJ' := hJ dx dy
  exact centralAverage_aux (mE := borel Eˣ) (hBE := @BorelSpace.mk Eˣ _ (borel Eˣ) rfl) F E
    dx dy hJ'.2.1 hJ'.2.2.2 hQ hT χ μ hχ hμ s hs φ h f hf b

end Main

end Langlands.Endoscopy.SU21.CentralAverageAux

namespace Langlands.Endoscopy.SU21

universe u v

/-- The open-cell formula for the intertwined test section and its central average on the
strip `0 < Re s < 1/2`, before Lemma 2.7.2 of AGIKMS. -/
theorem centralAverage (F : Type u) (E : Type v)
    [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [FiniteDimensional F E] [IsModuleTopology F E]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E] :
    CentralAverageStatement F E :=
  CentralAverageAux.centralAverage_of F E (jacobian F E) (jacquet F E)
    (traceConvergenceStatement F E)

end Langlands.Endoscopy.SU21
