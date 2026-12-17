import Langlands.Endoscopy.SU21.TraceIntegral
import Langlands.HarmonicAnalysis.LinearHaarScaling
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalMinimalModulusDeterminant
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.OppositeUnipotentDisplacement
import Langlands.Representation.Plancherel.FieldUnitsTopologyProof
import Langlands.Global.RankinSelberg.RealConvergenceAnalysis

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis Langlands.GroupScheme.SU3Root
open scoped NNReal ENNReal Topology

namespace Langlands.Endoscopy.SU21

universe u v

section AbsComparison

variable (F : Type u) (E : Type v)
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]

/-- On scalars, the residue-normalized absolute value of `E` is the power of that of `F` by the
degree. Both sides are the factor by which multiplication by the scalar scales Haar measure on
`E`. -/
theorem residueNormalizedAbsoluteValue_algebraMap (x : F) :
    LocalField.residueNormalizedAbsoluteValue E (algebraMap F E x) =
      LocalField.residueNormalizedAbsoluteValue F x ^ Module.finrank F E := by
  by_cases hx : x = 0
  · subst hx
    rw [map_zero, map_zero, map_zero, zero_pow Module.finrank_pos.ne']
  borelize E
  let μ : Measure E := Measure.addHaar
  let a : Fˣ := Units.mk0 x hx
  let z : Eˣ := Units.map (algebraMap F E : F →* E) a
  have h1 := map_mul_left_addHaar (F := E) μ z
  have h2 := map_mul_left_addHaar_algebra (F := F) μ z
  obtain ⟨K, hK, hK0⟩ := exists_compact_mem_nhds (0 : E)
  have hpos : μ K ≠ 0 := (Measure.measure_pos_of_mem_nhds μ hK0).ne'
  have htop : μ K ≠ ∞ := hK.measure_lt_top.ne
  have hK' := congrArg (fun ν : Measure E => ν K) (h1.symm.trans h2)
  simp only [Measure.smul_apply] at hK'
  have hc := (ENNReal.mul_left_inj hpos htop).mp hK'
  rw [ENNReal.coe_inj, inv_inj] at hc
  have hN : Units.map (Algebra.norm F : E →* F) z = a ^ Module.finrank F E := by
    ext
    simp [z, a, Algebra.norm_algebraMap]
  rw [hN, map_pow] at hc
  have hE := HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue E z
  have hF := HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue F a
  have hx' : (a : F) = x := rfl
  have hz' : (z : E) = algebraMap F E x := rfl
  rw [← hz', ← hE, hc, NNReal.coe_pow, hF, hx']

end AbsComparison

section Ultrametric

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Adding `1` to an element of absolute value greater than `1` does not change its absolute
value. -/
theorem residueNormalizedAbsoluteValue_one_add {w : K}
    (hw : 1 < LocalField.residueNormalizedAbsoluteValue K w) :
    LocalField.residueNormalizedAbsoluteValue K (1 + w) =
      LocalField.residueNormalizedAbsoluteValue K w := by
  set A := LocalField.residueNormalizedAbsoluteValue K
  have h1 : A 1 = 1 := map_one A
  apply le_antisymm
  · calc A (1 + w) ≤ max (A 1) (A w) := LocalField.residueNormalizedAbsoluteValue_add_le_max K 1 w
      _ = A w := by rw [h1]; exact max_eq_right hw.le
  · by_contra hlt
    replace hlt := not_le.mp hlt
    have h := LocalField.residueNormalizedAbsoluteValue_add_le_max K (1 + w) (-1)
    rw [show 1 + w + -1 = w by ring, AbsoluteValue.map_neg, h1] at h
    rcases le_max_iff.mp h with h' | h' <;> linarith

end Ultrametric

section Coordinate

variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]

/-- The skew line contains a nonzero vector: it is the kernel of the trace `E → F`. -/
theorem exists_traceZero_ne_zero [FiniteDimensional F E] : ∃ δ : TraceZero F E, δ ≠ 0 := by
  have hker : LinearMap.ker (Algebra.trace F E) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_self, Algebra.IsQuadraticExtension.finrank_eq_two]
    norm_num
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨⟨d, (mem_traceZero_iff F E d).mpr hd⟩, fun h => hd0 (congrArg Subtype.val h)⟩

/-- The scalar coordinate `y = x δ` on the skew line, as half the trace of `y / δ`. -/
def lineCoord (δ y : TraceZero F E) : F :=
  Algebra.trace F E (y.val * δ.val⁻¹) / 2

theorem lineCoord_lineMap [CharZero F] {δ : TraceZero F E} (hδ : δ ≠ 0) (x : F) :
    lineCoord δ (lineMap δ x) = x := by
  have hδ' : δ.val ≠ 0 := fun h => hδ (Subtype.ext h)
  change Algebra.trace F E (algebraMap F E x * δ.val * δ.val⁻¹) / 2 = x
  rw [mul_assoc, mul_inv_cancel₀ hδ', mul_one, Algebra.trace_algebraMap,
    Algebra.IsQuadraticExtension.finrank_eq_two, nsmul_eq_mul]
  push_cast
  field_simp

theorem lineMap_lineCoord [CharZero E] {δ : TraceZero F E} (hδ : δ ≠ 0) (y : TraceZero F E) :
    lineMap δ (lineCoord δ y) = y := by
  have hδ' : δ.val ≠ 0 := fun h => hδ (Subtype.ext h)
  apply Subtype.ext
  change algebraMap F E (Algebra.trace F E (y.val * δ.val⁻¹) / 2) * δ.val = y.val
  rw [map_div₀, algebraMap_trace, map_ofNat, map_mul, map_inv₀, bar_traceZero, bar_traceZero]
  field_simp
  ring

variable [TopologicalSpace F] [TopologicalSpace E] [IsTopologicalRing F]
  [FiniteDimensional F E] [IsModuleTopology F E] [CharZero F] [CharZero E]

/-- The scalar chart `x ↦ x δ` of the skew line as an isomorphism of topological groups. -/
def lineEquiv {δ : TraceZero F E} (hδ : δ ≠ 0) : F ≃ₜ+ TraceZero F E where
  toFun := lineMap δ
  invFun := lineCoord δ
  left_inv := lineCoord_lineMap hδ
  right_inv := lineMap_lineCoord hδ
  map_add' x x' := Subtype.ext (by
    change algebraMap F E (x + x') * δ.val = algebraMap F E x * δ.val + algebraMap F E x' * δ.val
    rw [map_add, add_mul])
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    change Continuous fun x : F => algebraMap F E x * δ.val
    simp_rw [← Algebra.smul_def]
    exact continuous_id.smul continuous_const
  continuous_invFun := by
    let L : E →ₗ[F] F := (Algebra.trace F E).comp (LinearMap.mulRight F δ.val⁻¹)
    have hL : Continuous L := IsModuleTopology.continuous_of_linearMap L
    exact (hL.comp continuous_subtype_val).div_const 2

omit [FiniteDimensional F E] in
theorem lineEquiv_apply_val {δ : TraceZero F E} (hδ : δ ≠ 0) (x : F) :
    (lineEquiv hδ x).val = algebraMap F E x * δ.val := rfl

end Coordinate

section Tail

variable {F : Type u} {E : Type v}
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    [MeasurableSpace F] [BorelSpace F]

/-- For a quadratic extension and `d ∈ E` with `1 + x d ≠ 0` for every scalar `x`, the function
`x ↦ |1 + x d|_E^{τ - 1}` is integrable for additive Haar measure on `F` when `τ < 1/2`. -/
theorem integrable_one_add_mul_rpow (ν : Measure F) [ν.IsAddHaarMeasure]
    (hdeg : Module.finrank F E = 2) {d : E} (hd : d ≠ 0)
    (h1d : ∀ x : F, 1 + algebraMap F E x * d ≠ 0) {τ : ℝ} (hτ : τ < 1 / 2) :
    Integrable (fun x : F => Real.exp ((τ - 1) *
      Real.log (LocalField.residueNormalizedAbsoluteValue E (1 + algebraMap F E x * d)))) ν := by
  set absF := LocalField.residueNormalizedAbsoluteValue F with habsF
  set absE := LocalField.residueNormalizedAbsoluteValue E with habsE
  set k : F → ℝ := fun x => Real.exp ((τ - 1) * Real.log (absE (1 + algebraMap F E x * d)))
    with hk
  -- continuity of the integrand
  have hcontE : Continuous fun x : F => absE (1 + algebraMap F E x * d) := by
    have h : Continuous fun x : F => (1 : E) + algebraMap F E x * d := by
      simp_rw [← Algebra.smul_def]
      exact continuous_const.add (continuous_id.smul continuous_const)
    exact (Plancherel.continuous_residueNormalizedAbsoluteValue E).comp h
  have hkc : Continuous k :=
    Real.continuous_exp.comp (continuous_const.mul
      (hcontE.log fun x => (AbsoluteValue.pos _ (h1d x)).ne'))
  -- the absolute value along the line
  set a := absE d with ha
  have ha0 : 0 < a := AbsoluteValue.pos _ hd
  have hA : ∀ x : F, absE (algebraMap F E x * d) = absF x ^ 2 * a := by
    intro x
    rw [map_mul, habsE, residueNormalizedAbsoluteValue_algebraMap F E x, hdeg]
  -- a scalar of absolute value `r < 1`
  set t := LocalField.uniformizer F with ht
  have ht0 : t ≠ 0 := LocalField.uniformizer_ne_zero F
  set r := absF t with hr
  have hr0 : 0 < r := AbsoluteValue.pos _ ht0
  have hr1 : r < 1 := by
    rw [hr, ht, habsF, LocalField.residueNormalizedAbsoluteValue_uniformizer, zpow_neg_one]
    have hq : (1 : ℝ) < LocalField.residueCardinality F := by
      exact_mod_cast LocalField.residueCardinality_gt_one F
    exact inv_lt_one_of_one_lt₀ hq
  set L := Real.log r with hL
  have hL0 : L < 0 := Real.log_neg hr0 hr1
  -- the radius beyond which `|1 + x d|_E = |x d|_E`
  set R : ℝ := max 1 a⁻¹ with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR1
  have hRa : 1 ≤ R ^ 2 * a := by
    have h : 1 ≤ R * a := by
      calc (1 : ℝ) = a⁻¹ * a := (inv_mul_cancel₀ ha0.ne').symm
        _ ≤ R * a := mul_le_mul_of_nonneg_right (le_max_right _ _) ha0.le
    nlinarith
  -- balls and their Haar measures
  let D : ℕ → Set F := fun n => {x | absF x ≤ R / r ^ n}
  have hDc : ∀ n, IsCompact (D n) := fun n =>
    LocalField.isCompact_residueNormalizedAbsoluteValue_le F _
  have hDm : ∀ n, MeasurableSet (D n) := fun n =>
    (isClosed_le (Plancherel.continuous_residueNormalizedAbsoluteValue F)
      continuous_const).measurableSet
  have hDfin : ∀ n, ν (D n) ≠ ∞ := fun n => (hDc n).measure_lt_top.ne
  have hDscale : ∀ n, ν.real (D n) = (r ^ n)⁻¹ * ν.real (D 0) := by
    intro n
    let T : Fˣ := Units.mk0 t ht0
    have hmap := map_mul_left_addHaar ν (T ^ n)
    have hpre : (fun x => ((T ^ n : Fˣ) : F) * x) ⁻¹' D 0 = D n := by
      ext x
      simp only [D, T, Set.mem_preimage, Set.mem_ofPred_eq, Units.val_pow_eq_pow_val,
        Units.val_mk0, map_mul, map_pow, pow_zero, div_one]
      rw [le_div_iff₀' (pow_pos hr0 n)]
    have h := congrArg (fun μ : Measure F => μ (D 0)) hmap
    simp only [Measure.smul_apply] at h
    rw [Measure.map_apply (measurable_const_mul _) (hDm 0), hpre] at h
    have hT : ((distribHaarChar F (T ^ n) : ℝ≥0) : ℝ) = r ^ n := by
      rw [map_pow, NNReal.coe_pow,
        HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue]
      rfl
    rw [Measure.real, h, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
      NNReal.coe_inv, hT]
    rfl
  -- shells
  let S : ℕ → Set F := fun n => {x | R / r ^ n < absF x ∧ absF x ≤ R / r ^ (n + 1)}
  have hSD : ∀ n, S n ⊆ D (n + 1) := fun n x hx => hx.2
  -- the integrand on a shell
  have hkS : ∀ n : ℕ, ∀ x ∈ S n, k x ≤ Real.exp (2 * n * (1 - τ) * L) := by
    intro n x hx
    have hxR : R / r ^ n < absF x := hx.1
    have hrn : 0 < r ^ n := pow_pos hr0 n
    have hpos : 0 < R / r ^ n := div_pos hR0 hrn
    have hinv1 : 1 ≤ (r ^ n)⁻¹ := one_le_inv₀ hrn |>.mpr (pow_le_one₀ hr0.le hr1.le)
    have hbig : (r ^ n)⁻¹ ^ 2 < absF x ^ 2 * a := by
      calc (r ^ n)⁻¹ ^ 2 ≤ (r ^ n)⁻¹ ^ 2 * (R ^ 2 * a) :=
            le_mul_of_one_le_right (by positivity) hRa
        _ = (R / r ^ n) ^ 2 * a := by rw [div_eq_mul_inv]; ring
        _ < absF x ^ 2 * a := by gcongr
    have hone : 1 < absE (algebraMap F E x * d) := by
      rw [hA]
      calc (1 : ℝ) ≤ (r ^ n)⁻¹ ^ 2 := one_le_pow₀ hinv1
        _ < absF x ^ 2 * a := hbig
    have hval : absE (1 + algebraMap F E x * d) = absF x ^ 2 * a := by
      rw [habsE, residueNormalizedAbsoluteValue_one_add hone, ← habsE, hA]
    have hlog : -(2 * n * L) ≤ Real.log (absE (1 + algebraMap F E x * d)) := by
      rw [hval]
      have h1 : Real.log ((r ^ n)⁻¹ ^ 2) = -(2 * n * L) := by
        rw [Real.log_pow, Real.log_inv, Real.log_pow]
        push_cast
        ring
      rw [← h1]
      exact Real.log_le_log (by positivity) hbig.le
    simp only [k]
    apply Real.exp_le_exp.mpr
    nlinarith
  -- the bound on the shell integrals
  set ρ := Real.exp ((1 - 2 * τ) * L) with hρ
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ < 1 := by
    rw [hρ, Real.exp_lt_one_iff]
    exact mul_neg_of_pos_of_neg (by linarith) hL0
  have hbound : ∀ n : ℕ, ∫ x in S n, ‖k x‖ ∂ν ≤ ν.real (D 0) * r⁻¹ * ρ ^ n := by
    intro n
    have hSfin : ν (S n) < ∞ :=
      lt_of_le_of_lt (measure_mono (hSD n)) (hDc (n + 1)).measure_lt_top
    have h1 : ‖∫ x in S n, ‖k x‖ ∂ν‖ ≤ Real.exp (2 * n * (1 - τ) * L) * ν.real (S n) := by
      apply norm_setIntegral_le_of_norm_le_const hSfin
      intro x hx
      rw [norm_norm, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hkS n x hx
    have h2 : ν.real (S n) ≤ (r ^ (n + 1))⁻¹ * ν.real (D 0) := by
      rw [← hDscale (n + 1)]
      exact measureReal_mono (hSD n) (hDfin (n + 1))
    have e1 : (r ^ (n + 1))⁻¹ = Real.exp (-(((n + 1 : ℕ) : ℝ) * L)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, hL, Real.exp_log hr0]
    have e2 : ρ ^ n = Real.exp ((n : ℝ) * ((1 - 2 * τ) * L)) := by
      rw [hρ, Real.exp_nat_mul]
    have e3 : r⁻¹ = Real.exp (-L) := by
      rw [Real.exp_neg, hL, Real.exp_log hr0]
    calc ∫ x in S n, ‖k x‖ ∂ν ≤ ‖∫ x in S n, ‖k x‖ ∂ν‖ := Real.le_norm_self _
      _ ≤ Real.exp (2 * n * (1 - τ) * L) * ν.real (S n) := h1
      _ ≤ Real.exp (2 * n * (1 - τ) * L) * ((r ^ (n + 1))⁻¹ * ν.real (D 0)) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = ν.real (D 0) * r⁻¹ * ρ ^ n := by
          have hx : Real.exp (2 * n * (1 - τ) * L) * Real.exp (-(((n + 1 : ℕ) : ℝ) * L)) =
              Real.exp (-L) * Real.exp ((n : ℝ) * ((1 - 2 * τ) * L)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            push_cast
            ring
          rw [e1, e2, e3, ← mul_assoc, hx]
          ring
  have hsum : Summable fun n : ℕ => ∫ x in S n, ‖k x‖ ∂ν :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _) hbound
      ((summable_geometric_of_lt_one hρ0 hρ1).mul_left _)
  -- the shells and the ball cover `F`
  have hcover : (Set.univ : Set F) ⊆ D 0 ∪ ⋃ n, S n := by
    intro x _
    by_cases hx : absF x ≤ R / r ^ 0
    · exact Or.inl hx
    · right
      have hex : ∃ n : ℕ, absF x ≤ R / r ^ (n + 1) := by
        obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (absF x / R) ((one_lt_inv₀ hr0).mpr hr1)
        refine ⟨n, ?_⟩
        rw [div_lt_iff₀ hR0, inv_pow] at hn
        have hle : R / r ^ n ≤ R / r ^ (n + 1) :=
          div_le_div_of_nonneg_left hR0.le (pow_pos hr0 _)
            (pow_le_pow_of_le_one hr0.le hr1.le (Nat.le_succ n))
        rw [div_eq_mul_inv, mul_comm] at hle
        exact (hn.le.trans hle).trans (le_of_eq (by rw [div_eq_mul_inv]))
      classical
      refine Set.mem_iUnion.mpr ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
      rcases h : Nat.find hex with _ | m
      · exact not_le.mp hx
      · exact not_le.mp (Nat.find_min hex (show m < Nat.find hex by omega))
  have hintS : IntegrableOn k (⋃ n, S n) ν :=
    integrableOn_iUnion_of_summable_integral_norm
      (fun n => (hkc.continuousOn.integrableOn_compact (hDc (n + 1))).mono_set (hSD n)) hsum
  have hint0 : IntegrableOn k (D 0) ν := hkc.continuousOn.integrableOn_compact (hDc 0)
  exact integrableOn_univ.mp ((hint0.union hintS).mono_set hcover)

end Tail

section Line

variable {F : Type u} {E : Type v}
    [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [FiniteDimensional F E] [IsModuleTopology F E]

/-- The real exponent `log |1 + y|_E` on the skew line. -/
def lineLog (y : TraceZero F E) : ℝ :=
  Real.log (LocalField.residueNormalizedAbsoluteValue E (shiftUnit y : E))

omit [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F E] [IsModuleTopology F E] in
theorem continuous_lineLog : Continuous (lineLog (F := F) (E := E)) := by
  refine Continuous.log ((Plancherel.continuous_residueNormalizedAbsoluteValue E).comp ?_)
    fun y => (AbsoluteValue.pos _ (shiftUnit y).ne_zero).ne'
  change Continuous fun y : TraceZero F E => (1 : E) + y.val
  exact continuous_const.add continuous_subtype_val

omit [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F E] [IsModuleTopology F E] in
theorem continuous_shiftUnit : Continuous (shiftUnit : TraceZero F E → Eˣ) := by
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

variable [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E]

/-- For `τ < 1/2`, `|1 + y|_E^{τ - 1}` is integrable on the skew line for every additive Haar
measure. -/
theorem integrable_exp_lineLog (dy : AdditiveHaarMeasure (TraceZero F E)) {τ : ℝ}
    (hτ : τ < 1 / 2) : Integrable (fun y => Real.exp ((τ - 1) * lineLog y)) dy.measure := by
  obtain ⟨δ, hδ⟩ := exists_traceZero_ne_zero (F := F) (E := E)
  let e : F ≃ₜ+ TraceZero F E := lineEquiv hδ
  let ν : Measure F := dy.measure.map e.symm
  have : ν.IsAddHaarMeasure := ContinuousAddEquiv.isAddHaarMeasure_map dy.measure e.symm
  let me : F ≃ᵐ TraceZero F E := e.toHomeomorph.toMeasurableEquiv
  have hdy : dy.measure = ν.map me := (MeasurableEquiv.map_map_symm me).symm
  rw [hdy, integrable_map_equiv me]
  have hδ' : δ.val ≠ 0 := fun h => hδ (Subtype.ext h)
  have h1d : ∀ x : F, 1 + algebraMap F E x * δ.val ≠ 0 := fun x =>
    (shiftUnit (lineMap δ x)).ne_zero
  exact integrable_one_add_mul_rpow ν (Algebra.IsQuadraticExtension.finrank_eq_two F E) hδ' h1d hτ

end Line

/-- **AGIKMS, Lemma 2.7.2, convergence.** For a unitary character `χ` of `Eˣ` and any additive
Haar measure on the skew line, `A(s, χ)` converges absolutely and is complex analytic on
`Re s < 1/2`. -/
theorem traceConvergenceStatement (F : Type u) (E : Type v)
    [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [FiniteDimensional F E] [IsModuleTopology F E]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E] :
    TraceConvergenceStatement F E := by
  intro dy χ hχ s hs
  have hval : ∀ (y : TraceZero F E) (s : ℂ), lineIntegrand χ s y =
      (χ (shiftUnit y) : ℂ) * Complex.exp ((s - 1) * (lineLog y : ℂ)) := fun y s => rfl
  have hχc : Continuous fun y : TraceZero F E => (χ (shiftUnit y) : ℂ) :=
    Units.continuous_val.comp ((map_continuous χ).comp (continuous_shiftUnit (F := F) (E := E)))
  have hLc : Continuous fun y : TraceZero F E => (lineLog y : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_lineLog (F := F) (E := E))
  have hmeas : ∀ s : ℂ, AEStronglyMeasurable (lineIntegrand χ s) dy.measure := by
    intro s
    have h : Continuous (lineIntegrand (F := F) χ s) := by
      have h' : lineIntegrand (F := F) χ s = fun y =>
          (χ (shiftUnit y) : ℂ) * Complex.exp ((s - 1) * (lineLog y : ℂ)) := funext fun y => hval y s
      rw [h']
      exact hχc.mul (Complex.continuous_exp.comp (continuous_const.mul hLc))
    exact h.aestronglyMeasurable
  have hnorm : ∀ (y : TraceZero F E) (s : ℂ),
      ‖lineIntegrand χ s y‖ = Real.exp ((s.re - 1) * lineLog y) := by
    intro y s
    rw [hval, norm_mul, hχ, one_mul, Complex.norm_exp]
    congr 1
    simp [Complex.mul_re]
  refine ⟨(integrable_exp_lineLog dy hs).mono' (hmeas s) (ae_of_all _ fun y => (hnorm y s).le), ?_⟩
  -- analyticity: `A(s, χ) = G(-s)` for an exponential family `G`
  let f : TraceZero F E → ℂ := fun y => (χ (shiftUnit y) : ℂ) * Complex.exp (-(lineLog y : ℂ))
  let ℓ : TraceZero F E → ℝ := fun y => -lineLog y
  have hfm : AEStronglyMeasurable f dy.measure :=
    (hχc.mul (Complex.continuous_exp.comp hLc.neg)).aestronglyMeasurable
  have hℓm : AEStronglyMeasurable ℓ dy.measure := (continuous_lineLog (F := F) (E := E)).neg.aestronglyMeasurable
  have hint : ∀ t : ℝ, -1 / 2 < t →
      Integrable (fun y => ‖f y‖ * Real.exp (t * ℓ y)) dy.measure := by
    intro t ht
    refine (integrable_exp_lineLog dy (τ := -t) (by linarith)).congr (ae_of_all _ fun y => ?_)
    simp only [f, ℓ]
    rw [norm_mul, hχ, one_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
      ← Real.exp_add]
    congr 1
    ring
  have hG := Langlands.Global.RankinSelbergGlobal.RealConvergenceAnalysis.differentiableOn_integral_cexp_mul
    hfm hℓm hint
  have heq : lineIntegral dy χ =
      (fun u : ℂ => ∫ y, f y * Complex.exp (u * (ℓ y : ℂ)) ∂dy.measure) ∘ Neg.neg := by
    funext s
    simp only [lineIntegral, Function.comp_apply]
    congr 1
    funext y
    rw [hval]
    simp only [f, ℓ]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hD : DifferentiableOn ℂ (lineIntegral dy χ) {s : ℂ | s.re < 1 / 2} := by
    rw [heq]
    refine hG.comp (differentiableOn_neg _) fun s hs => ?_
    simp only [Set.mem_ofPred_eq, Complex.neg_re] at hs ⊢
    linarith
  exact hD.analyticAt ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds hs)

end Langlands.Endoscopy.SU21
