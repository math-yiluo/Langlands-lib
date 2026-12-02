import Langlands.Representation.GodementJacquet.SimpleAlgebra.CuspidalScalarSupport
import Langlands.Representation.GodementJacquet.SimpleAlgebra.ZetaHaar
import Langlands.Representation.GodementJacquet.CentralScalingRecurrence
import Langlands.Representation.GodementJacquet.CompactMatrixLaurent
import Langlands.Representation.RankinSelberg.RationalEvaluation

/-! # Rational continuation of cuspidal zeta integrals -/

noncomputable section

set_option autoImplicit false

namespace Langlands.GodementJacquet.SimpleAlgebra

open MeasureTheory Filter Set _root_.Topology
open Langlands.HarmonicAnalysis Langlands.RankinSelberg
open Langlands.Automorphic.DivisionHeckeClass Langlands.LocalFactor.PadicAbelian

universe u

section Test

variable {B : Type*} [Ring B] [TopologicalSpace B] [IsTopologicalRing B]

/-- Left multiplication by a unit is a homeomorphism of the underlying algebra. -/
def unitLeftHomeomorph (g : Bˣ) : B ≃ₜ B where
  toEquiv := g.mulLeft
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

/-- The finite difference cuts off the germ at zero by subtracting an inverse translate. -/
def simpleTestDifference (z : Bˣ) (Φ : SchwartzBruhat B) : SchwartzBruhat B :=
  Φ - Hecke.TestFunction.pullback (unitLeftHomeomorph z⁻¹) Φ

@[simp] theorem simpleTestDifference_apply (z : Bˣ) (Φ : SchwartzBruhat B) (x : B) :
    simpleTestDifference z Φ x = Φ x - Φ ((z⁻¹ : Bˣ).val * x) := rfl

end Test

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData)
  {B : Type u} [Ring B] [Algebra F.Carrier B] [FiniteDimensional F.Carrier B]
  {n : ℕ} [Algebra.IsCentral F.Carrier B] [IsSimpleRing B]

/-- The real abscissa at which the central scalar tail has ratio of norm one. -/
def simpleZetaAbscissa (n : ℕ) (c : ℂˣ) : ℝ :=
  Real.log ‖(c : ℂ)‖ / ((n : ℝ) * Real.log (T.residueCardinality : ℝ))

@[simp] theorem simpleZetaAbscissa_inv (c : ℂˣ) :
    simpleZetaAbscissa T n c⁻¹ = -simpleZetaAbscissa T n c := by
  simp only [simpleZetaAbscissa, Units.val_inv_eq_inv_val, norm_inv, Real.log_inv, neg_div]

omit [Algebra.IsCentral F.Carrier B] in
/-- The central ratio contracts above the abscissa from the scalar at the uniformizer. -/
theorem norm_simpleCentralRatio_lt_one_iff (hn : Module.finrank F.Carrier B = n ^ 2)
    (c : ℂˣ) (s : ℂ) :
    ‖(c : ℂ) * simpleWeight T n (uniformizerScalar T B) s‖ < 1 ↔
      simpleZetaAbscissa T n c < s.re := by
  have hq : (1 : ℝ) < T.residueCardinality := by exact_mod_cast T.residueCardinality_gt_one
  have hq₀ : (0 : ℝ) < T.residueCardinality := zero_lt_one.trans hq
  have hc : 0 < ‖(c : ℂ)‖ := norm_pos_iff.mpr c.ne_zero
  have hN : 0 < (n : ℝ) * Real.log (T.residueCardinality : ℝ) :=
    mul_pos (by exact_mod_cast degree_pos hn) (Real.log_pos hq)
  have he : ‖(c : ℂ) * simpleWeight T n (uniformizerScalar T B) s‖ =
      Real.exp (Real.log ‖(c : ℂ)‖ - s.re * ((n : ℝ) * Real.log (T.residueCardinality : ℝ))) := by
    simp only [simpleWeight, simpleNormOrder_uniformizerScalar T hn, zpow_natCast,
      norm_mul, norm_pow, spectralPoint, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hq₀, Complex.neg_re, Real.rpow_def_of_pos hq₀]
    rw [← Real.exp_nat_mul, ← Real.exp_log hc, ← Real.exp_add]
    congr 1
    rw [Real.log_exp]
    ring
  rw [he, ← Real.exp_zero, Real.exp_lt_exp, sub_neg, simpleZetaAbscissa, div_lt_iff₀ hN]

section Recurrence

private def unitRegularAbs : Bˣ →* ℝ where
  toFun g := T.normalizedAbs (Algebra.norm F.Carrier (g : B))
  map_one' := by simp [T.normalizedAbs_one]
  map_mul' g h := by rw [Units.val_mul, map_mul, T.normalizedAbs_mul]

omit [FiniteDimensional F.Carrier B] [Algebra.IsCentral F.Carrier B] [IsSimpleRing B] in
private theorem unitRegularAbs_pos (g : Bˣ) : 0 < unitRegularAbs T g :=
  T.normalizedAbs_pos (Units.map (Algebra.norm F.Carrier) g).ne_zero

private theorem unitRegularAbs_uniformizerScalar_lt_one
    (hn : Module.finrank F.Carrier B = n ^ 2) :
    unitRegularAbs T (uniformizerScalar T B) < 1 := by
  have hq : (1 : ℝ) < T.residueCardinality := by exact_mod_cast T.residueCardinality_gt_one
  have hn' : 0 < (n : ℤ) := by exact_mod_cast degree_pos hn
  have he : -(n : ℤ) * (n : ℤ) < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hn') hn'
  let z := uniformizerScalar T B
  have hz : Algebra.norm F.Carrier (z : B) ≠ 0 := (Units.map (Algebra.norm F.Carrier) z).ne_zero
  change T.normalizedAbs (Algebra.norm F.Carrier (z : B)) < 1
  rw [T.normalizedAbs_of_ne_zero hz, ord_regularNorm T hn, simpleNormOrder_uniformizerScalar T hn]
  simpa only [neg_mul, zpow_zero] using zpow_lt_zpow_right₀ hq he

omit [Algebra.IsCentral F.Carrier B] [IsSimpleRing B] in
private theorem exists_inverse_orbit_test_zero [TopologicalSpace B] (z : Bˣ)
    (hz : unitRegularAbs T z < 1)
    (Φ : SchwartzBruhat B) (g : Bˣ) :
    letI := T.topology
    ∀ [IsModuleTopology F.Carrier B], ∃ N : ℕ, Φ (((z⁻¹ ^ N * g : Bˣ) : B)) = 0 := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro _
  obtain ⟨M, hM⟩ := Φ.hasCompactSupport.exists_bound_of_continuousOn
    (T.continuous_normalizedAbs.comp (continuous_regularNorm (K := F.Carrier) (B := B))).continuousOn
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (M / unitRegularAbs T g)
    ((one_lt_inv₀ (unitRegularAbs_pos T z)).mpr hz)
  refine ⟨N, ?_⟩
  by_contra hn
  have hbound := hM _ (subset_tsupport _ hn)
  change ‖unitRegularAbs T (z⁻¹ ^ N * g)‖ ≤ M at hbound
  rw [Real.norm_of_nonneg (unitRegularAbs_pos T _).le, map_mul, map_pow, map_inv] at hbound
  exact (not_lt_of_ge hbound) ((div_lt_iff₀ (unitRegularAbs_pos T g)).mp hN)

variable [MeasurableSpace B]

/-- A shifted zeta integral has its rational value, including absolute convergence and
regularity at the spectral point, on a specified half-plane in the unshifted parameter. -/
def HasSimpleZetaValueAbove (n : ℕ) (μ : Measure B) (Φ f : B → ℂ) (a : ℝ)
    (R : RatFunc ℂ) : Prop :=
  ∀ s : ℂ, a < (s + simpleZetaShift n).re →
    Integrable (simpleZetaIntegrand T.normalizedAbs n Φ f (s + simpleZetaShift n)) μ ∧
    RationalEvaluation.RegularAt R (spectralPoint T.residueCardinality s) ∧
    simpleZetaIntegral T.normalizedAbs n μ Φ f (s + simpleZetaShift n) =
      RatFunc.eval (RingHom.id ℂ) (spectralPoint T.residueCardinality s) R

omit [FiniteDimensional F.Carrier B] [Algebra.IsCentral F.Carrier B] [IsSimpleRing B] in
theorem HasSimpleZetaValueAbove.hasShifted {μ : Measure B} {Φ f : B → ℂ} {a : ℝ}
    {R : RatFunc ℂ} (h : HasSimpleZetaValueAbove T n μ Φ f a R) :
    HasShiftedSimpleZetaValue T.residueCardinality T.normalizedAbs n μ Φ f R := by
  have hb (s : ℂ) (hs : a - (simpleZetaShift n).re < s.re) :
      a < (s + simpleZetaShift n).re := by
    rw [Complex.add_re]
    linarith
  exact ⟨⟨a - (simpleZetaShift n).re, fun s hs => (h s (hb s hs)).1⟩,
    a - (simpleZetaShift n).re, fun s hs => (h s (hb s hs)).2⟩

variable [TopologicalSpace B] [BorelSpace B] [MeasurableSpace Bˣ] [BorelSpace Bˣ]

/-- A compact scalar cover and covariance give actual convergence and a rational value
throughout the right half-plane of the geometric recurrence. -/
theorem exists_simpleZetaValue_of_scalarSupport (hn : Module.finrank F.Carrier B = n ^ 2)
    (μ : Measure B) [μ.IsAddHaarMeasure] (Φ : SchwartzBruhat B) (f : B → ℂ)
    (hf₀ : ∀ x : B, ¬ IsUnit x → f x = 0) (hf : Continuous (fun g : Bˣ => f (g : B)))
    (c : ℂˣ) (hcov : ∀ g : Bˣ, f ((uniformizerScalar T B * g : Bˣ) : B) = (c : ℂ) * f (g : B))
    (C : Set Bˣ) (hC : IsCompact C)
    (hs : Function.support (fun g : Bˣ => f (g : B)) ⊆ scalarSaturation F.Carrier C) :
    letI := T.topology
    ∀ [IsModuleTopology F.Carrier B],
      ∃ R : RatFunc ℂ, HasSimpleZetaValueAbove T n μ Φ f (simpleZetaAbscissa T n c) R := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro _
  have := T.fieldT2
  have := IsModuleTopology.isTopologicalRing F.Carrier B
  let μG := simpleUnitHaar T μ
  have : μG.IsHaarMeasure := simpleUnitHaar_isHaarMeasure T μ
  let z := uniformizerScalar T B
  let t := simpleZetaShift n
  let Ψ := simpleTestDifference z Φ
  let J (Φ' : SchwartzBruhat B) (s : ℂ) (g : Bˣ) := Φ' (g : B) * f (g : B) * simpleWeight T n g s
  have hΨ₀ : Ψ 0 = 0 := by simp [Ψ]
  have hΨ : HasCompactSupport (J Ψ t) :=
    (hasCompactSupport_test_mul_of_scalarSaturation Ψ hΨ₀ _ C hC hs).mul_right
  have hJ (Φ' : SchwartzBruhat B) (s : ℂ) : Continuous (J Φ' s) :=
    ((Φ'.continuous.comp Units.continuous_val).mul hf).mul (continuous_simpleWeight T s)
  have hq : 0 < T.residueCardinality := Nat.zero_lt_one.trans T.residueCardinality_gt_one
  obtain ⟨A, hA⟩ := exists_laurent_integral_discreteWeight μG _ hq _
    (continuous_simpleNormOrder T (n := n) (B := B)) _ (hJ Ψ t) hΨ
  have hLaurent (s : ℂ) : Integrable (J Ψ (s + t)) μG ∧
      (∫ g, J Ψ (s + t) g ∂μG) = laurentEval (spectralUnit hq s) A := by
    have he : J Ψ (s + t) = fun g =>
        J Ψ t g * spectralPoint T.residueCardinality s ^ simpleNormOrder T n g := by
      funext g
      simp only [J, add_comm s t, simpleWeight_add T, mul_assoc]
      rfl
    rw [he]
    exact hA s
  let ratio (s : ℂ) := (c : ℂ) * simpleWeight T n z (s + t)
  let D : LaurentCoefficients := 1 - LaurentPolynomial.C ((c : ℂ) * simpleWeight T n z t) *
    LaurentPolynomial.T (n : ℤ)
  have hD (s : ℂ) : laurentEval (spectralUnit hq s) D = 1 - ratio s := by
    simp only [D, map_sub, map_one, map_mul, laurentEval_C, laurentEval_T, coe_spectralUnit, ratio]
    rw [add_comm s t, simpleWeight_add T, mul_assoc]
    simp [simpleWeight, z, simpleNormOrder_uniformizerScalar T hn]
  refine ⟨laurentToRatFunc A / laurentToRatFunc D, fun s hs' => ?_⟩
  have hr : ‖ratio s‖ < 1 := (norm_simpleCentralRatio_lt_one_iff T hn c (s + t)).mpr hs'
  let e : Bˣ ≃ᵐ Bˣ := MeasurableEquiv.mulLeft z⁻¹
  have hrec : geometricDifference e (ratio s) (J Φ (s + t)) = J Ψ (s + t) := by
    funext g
    have hcov' (g' : Bˣ) : f ((z * g' : Bˣ) : B) = (c : ℂ) * f (g' : B) := hcov g'
    have hfg : f (g : B) = (c : ℂ) * f ((z⁻¹ : Bˣ).val * (g : B)) := by
      simpa only [mul_inv_cancel_left, Units.val_mul] using hcov' (z⁻¹ * g)
    have hw : simpleWeight T n g (s + t) =
        simpleWeight T n z (s + t) * simpleWeight T n (z⁻¹ * g) (s + t) := by
      simpa only [mul_inv_cancel_left] using simpleWeight_mul T hn z (z⁻¹ * g) (s + t)
    simp only [geometricDifference, J, Ψ, simpleTestDifference_apply, e, ratio,
      MeasurableEquiv.coe_mulLeft, Units.val_mul]
    rw [hfg, hw]
    ring
  have hzero (g : Bˣ) : ∃ N : ℕ, J Φ (s + t) ((e : Bˣ → Bˣ)^[N] g) = 0 := by
    obtain ⟨N, hN⟩ := exists_inverse_orbit_test_zero T z
      (unitRegularAbs_uniformizerScalar_lt_one T hn) Φ g
    refine ⟨N, ?_⟩
    simp only [J, e, MeasurableEquiv.coe_mulLeft, mul_left_iterate_apply, hN, zero_mul]
  obtain ⟨hI, heq⟩ := integral_eq_div_of_geometricDifference μG e
    (measurePreserving_mul_left μG z⁻¹) (ratio s) hr _ (hJ Φ _).measurable
    (hrec ▸ (hLaurent s).1) hzero
  have hr₀ : 1 - ratio s ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h, norm_one] at hr
    exact (lt_irrefl _ hr)
  let x := spectralUnit hq s
  have hDe : RatFunc.eval (RingHom.id ℂ) (x : ℂ) (laurentToRatFunc D) = 1 - ratio s :=
    (eval_laurentToRatFunc x D).trans (hD s)
  have hDe₀ : RatFunc.eval (RingHom.id ℂ) (x : ℂ) (laurentToRatFunc D) ≠ 0 := hDe ▸ hr₀
  refine ⟨(integrable_simpleZetaIntegrand_iff T hn μ Φ f hf₀ _).mpr hI,
    ?_, ?_⟩
  · simpa only [div_eq_mul_inv, x, coe_spectralUnit] using
      RationalEvaluation.RegularAt.mul (laurentToRatFunc_regular x A)
        (RationalEvaluation.RegularAt.inv hDe₀)
  · rw [simpleZetaIntegral_eq_unitIntegral T hn μ Φ f hf₀]
    change (∫ g, J Φ (s + t) g ∂μG) = RatFunc.eval (RingHom.id ℂ) (x : ℂ) _
    rw [heq, hrec, (hLaurent s).2, RationalEvaluation.eval_div (laurentToRatFunc_regular x A) hDe₀,
      hDe, eval_laurentToRatFunc x A]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The ordinary and inverse cuspidal coefficients have actual rational zeta values in
half-planes with opposite unshifted abscissae, common to all tests and coefficients. -/
theorem exists_cuspidal_simpleZetaValues (hn : Module.finrank F.Carrier B = n ^ 2)
    (μ : Measure B) [μ.IsAddHaarMeasure] (ρ : Representation ℂ Bˣ V)
    (ha : Langlands.IsAdmissible ρ) (hi : ρ.IsIrreducible)
    (hc : IsAbsolutelyCuspidal F.Carrier ρ) :
    letI := T.topology
    ∀ [IsModuleTopology F.Carrier B],
      ∃ a : ℝ, ∀ Φ Ψ : SchwartzBruhat B, ∀ f ∈ simpleCoefficients ρ, ∃ R R' : RatFunc ℂ,
        HasSimpleZetaValueAbove T n μ Φ f a R ∧
        HasSimpleZetaValueAbove T n μ Ψ (fun x => f (Ring.inverse x)) (-a) R' := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro _
  have := IsModuleTopology.isTopologicalRing F.Carrier B
  obtain ⟨ω, hω⟩ := exists_simpleCoefficient_scalarCharacter F.Carrier ρ ha hi
  let ϖ := uniformizerUnit T
  let c := ω ϖ
  let z := uniformizerScalar T B
  have hz : algebraScalarUnit F.Carrier ϖ = z := rfl
  refine ⟨simpleZetaAbscissa T n c, fun Φ Ψ f hf => ?_⟩
  let f' (x : B) := f (Ring.inverse x)
  have hfc := continuous_of_mem_biSmoothMatrixCoefficients ρ _ hf.1
  have hf'c : Continuous (fun g : Bˣ => f' (g : B)) := by
    simpa only [f', Function.comp_def, Ring.inverse_unit] using hfc.comp
      (continuous_inv : Continuous (Inv.inv : Bˣ → Bˣ))
  have hf'₀ (x : B) (hx : ¬ IsUnit x) : f' x = 0 := by
    change f (Ring.inverse x) = 0
    rw [Ring.inverse_non_unit _ hx]
    exact hf.2 0 (by simp)
  have hcov (g : Bˣ) : f ((z * g : Bˣ) : B) = (c : ℂ) * f (g : B) := by
    simpa only [hz, c] using hω f hf ϖ g
  have hcov' (g : Bˣ) : f' ((z * g : Bˣ) : B) = (↑c⁻¹ : ℂ) * f' (g : B) := by
    simp only [f', Ring.inverse_unit, mul_inv_rev]
    have hcomm : g⁻¹ * z⁻¹ = z⁻¹ * g⁻¹ :=
      Subgroup.mem_center_iff.mp
        ((Subgroup.center Bˣ).inv_mem (hz ▸ algebraScalarUnit_mem_center F.Carrier ϖ)) g⁻¹
    rw [hcomm]
    simpa only [map_inv, hz, c] using hω f hf ϖ⁻¹ g⁻¹
  obtain ⟨C, hC, hCs⟩ := exists_compact_scalarSupport T ρ hc hf ω (hω f hf)
  have hC's : Function.support (fun g : Bˣ => f' (g : B)) ⊆
      scalarSaturation F.Carrier (Inv.inv '' C) := by
    intro g hg
    apply mem_scalarSaturation_inv
    apply hCs
    simpa only [Function.mem_support, f', Ring.inverse_unit] using hg
  obtain ⟨R, hR⟩ := exists_simpleZetaValue_of_scalarSupport T hn μ Φ f hf.2 hfc c hcov C hC hCs
  obtain ⟨R', hR'⟩ := exists_simpleZetaValue_of_scalarSupport T hn μ Ψ f' hf'₀ hf'c c⁻¹ hcov'
    (Inv.inv '' C) (hC.image continuous_inv) hC's
  exact ⟨R, R', hR, by simpa only [simpleZetaAbscissa_inv] using hR'⟩

end Recurrence

end Langlands.GodementJacquet.SimpleAlgebra
