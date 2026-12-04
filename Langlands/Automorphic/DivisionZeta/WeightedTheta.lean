import Langlands.Automorphic.DivisionZeta.QuotientWeights
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Weighted theta kernels and their unfolding -/

noncomputable section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped CategoryTheory.MonObj Classical ENNReal TensorProduct

namespace Langlands.Automorphic.DivisionZeta

/- Under `Nontrivial A` the instance `Module.FaithfullyFlat.instOfNontrivialOfFree` would give a
second proof of `Module.Free F A`, and hence a second elaboration of the group scheme
`FiniteAlgebraUnits.groupScheme (Module.finBasis F A)`.  The two are definitionally equal, but the
group scheme is reducible and unifying them unfolds its construction; keep the instance path used
by the definitions of the statement module. -/
attribute [-instance] Module.FaithfullyFlat.instOfNontrivialOfFree

open Global GroupScheme CentralSimple AdelicGroupPoints
open Global.RankinSelbergGlobal Global.RankinSelbergGlobal.EqualAnalytic

variable (F A : Type) [Field F] [NumberField F] [Ring A] [Algebra F A]
  [FiniteDimensional F A]

local notation "B" => AdelicAlgebra F A
local notation "d" => Module.finrank F A
local notation "G" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)
local notation "P" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "Γ" => rationalNormOneSubgroup F G
local notation "Γr" => RationalGroupPoints F G
local notation "μ" => (Measure.haar : Measure H)

local instance latticeCountable : Countable Γ :=
  LeftCosetSpace.countable_of_isDiscrete Γ (isDiscrete_rationalNormOneSubgroup F G)

local instance rationalCountable : Countable Γr := (rationalLatticeEquiv F A).injective.countable

variable (D : DivisionDomain F A)
local notation "ν" => DivisionDomain.measure D

section Unfolding

set_option maxHeartbeats 1600000 in
private theorem lintegral_unfold {f : H → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y : H, f y ∂μ = ∫⁻ y : H, ∑' q : Γr, f (rationalNormOne F G q * y) ∂ν := by
  rw [D.fundamentalDomain.lintegral_eq_tsum'' f, lintegral_tsum]
  · exact ((rationalLatticeEquiv F A).toEquiv.tsum_eq
      (fun q : Γ => ∫⁻ y : H, f (q.val * y) ∂ν)).symm
  · intro q
    exact (hf.comp (measurable_const.mul measurable_id)).aemeasurable

set_option maxHeartbeats 1600000 in
private theorem integral_unfold {f : H → ℂ} (hf : Measurable f) (hi : Integrable f μ) :
    ∫ y : H, f y ∂μ = ∫ y : H, ∑' q : Γr, f (rationalNormOne F G q * y) ∂ν := by
  have hm (q : Γr) : AEStronglyMeasurable (fun y : H => f (rationalNormOne F G q * y)) ν :=
    (hf.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
  have hs : ∑' q : Γr, ∫⁻ y : H, ‖f (rationalNormOne F G q * y)‖ₑ ∂ν ≠ ⊤ := by
    rw [← lintegral_tsum (fun q => (hm q).enorm), ← lintegral_unfold F A D hf.enorm]
    exact hi.hasFiniteIntegral.ne
  rw [D.fundamentalDomain.integral_eq_tsum'' f hi, integral_tsum hm hs]
  exact ((rationalLatticeEquiv F A).toEquiv.tsum_eq
    (fun q : Γ => ∫ y : H, f (q.val * y) ∂ν)).symm

end Unfolding

set_option maxHeartbeats 1600000 in
/-- The nonzero theta kernel integrated against two weights on the transversal. -/
def weightedTheta (Φ : B → ℂ) (a b : H → ℂ) (t : ℝ) : ℂ :=
  ∫ p : H × H, (a p.1 * b p.2) * divisionTheta F A Φ p.1.val (p.2.val * divisionRay F A t)
    ∂(ν).prod ν

/-- The product of the two periods that multiplies each zero term in Poisson summation. -/
def weightPeriod (a b : H → ℂ) : ℂ := (∫ x : H, a x ∂ν) * (∫ y : H, b y ∂ν)

/-- The product of the two L¹ norms on the transversal. -/
def weightMass (a b : H → ℂ) : ℝ := (∫ x : H, ‖a x‖ ∂ν) * (∫ y : H, ‖b y‖ ∂ν)

theorem weightMass_nonneg (a b : H → ℂ) : 0 ≤ weightMass F A D a b :=
  mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)

section Measurability

set_option maxHeartbeats 1600000 in
private theorem continuous_kernelLeft :
    Continuous (fun p : ℝ × (H × H) => p.2.1.val) :=
  continuous_subtype_val.comp (continuous_fst.comp continuous_snd)

set_option maxHeartbeats 1600000 in
private theorem continuous_kernelRight :
    Continuous (fun p : ℝ × (H × H) => p.2.2.val * divisionRay F A p.1) :=
  (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).mul
    ((continuous_divisionRay F A).comp continuous_fst)

set_option maxHeartbeats 1600000 in
private theorem stronglyMeasurable_thetaKernel {Φ : B → ℂ} (hΦ : Continuous (rowTest F A Φ)) :
    StronglyMeasurable (fun p : ℝ × (H × H) =>
      divisionTheta F A Φ p.2.1.val (p.2.2.val * divisionRay F A p.1)) := by
  unfold divisionTheta
  refine StronglyMeasurable.tsum fun q => ?_
  exact ((continuous_unitTest F A hΦ).comp
    (((continuous_kernelLeft F A).inv.mul continuous_const).mul
      (continuous_kernelRight F A))).stronglyMeasurable

set_option maxHeartbeats 1600000 in
private theorem measurable_thetaNormKernel {Φ : B → ℂ} (hΦ : Continuous (rowTest F A Φ)) :
    Measurable (fun p : ℝ × (H × H) =>
      divisionThetaNorm F A Φ p.2.1.val (p.2.2.val * divisionRay F A p.1)) := by
  unfold divisionThetaNorm
  refine (StronglyMeasurable.tsum fun q => ?_).measurable
  exact ((continuous_unitTest F A hΦ).comp
    (((continuous_kernelLeft F A).inv.mul continuous_const).mul
      (continuous_kernelRight F A))).enorm.stronglyMeasurable

set_option maxHeartbeats 1600000 in
private theorem measurable_weightedThetaKernel {Φ : B → ℂ} (hΦ : Continuous (rowTest F A Φ))
    {a b : H → ℂ} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun p : ℝ × (H × H) => (a p.2.1 * b p.2.2) *
      divisionTheta F A Φ p.2.1.val (p.2.2.val * divisionRay F A p.1)) := by
  have h1 : Measurable (fun p : ℝ × (H × H) => a p.2.1) :=
    ha.comp (measurable_fst.comp measurable_snd)
  have h2 : Measurable (fun p : ℝ × (H × H) => b p.2.2) :=
    hb.comp (measurable_snd.comp measurable_snd)
  exact (h1.mul h2).mul (stronglyMeasurable_thetaKernel F A hΦ).measurable

set_option maxHeartbeats 1600000 in
private theorem measurable_weightedKernel {Φ : B → ℂ} (hΦ : Continuous (rowTest F A Φ))
    {a b : H → ℂ} (ha : Measurable a) (hb : Measurable b) (t : ℝ) :
    Measurable (fun p : H × H => (a p.1 * b p.2) *
      divisionTheta F A Φ p.1.val (p.2.val * divisionRay F A t)) :=
  (measurable_weightedThetaKernel F A hΦ ha hb).comp (measurable_prodMk_left (x := t))

set_option maxHeartbeats 1600000 in
theorem measurable_weightedTheta {Φ : B → ℂ} (hΦ : Continuous (rowTest F A Φ))
    {a b : H → ℂ} (ha : Measurable a) (hb : Measurable b) :
    Measurable (weightedTheta F A D Φ a b) := by
  have h : StronglyMeasurable (fun t : ℝ => ∫ p : H × H, (a p.1 * b p.2) *
      divisionTheta F A Φ p.1.val (p.2.val * divisionRay F A t) ∂(ν).prod ν) :=
    (measurable_weightedThetaKernel F A hΦ ha hb).stronglyMeasurable.integral_prod_right'
  exact h.measurable

end Measurability

section Bounds

set_option maxHeartbeats 1600000 in
private theorem thetaNorm_weight_bound {Φ : B → ℂ} {a b : H → ℂ}
    (ha : Measurable a) (hb : Measurable b) (ha1 : Integrable a ν) (hb1 : Integrable b ν)
    (t : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hBound : ∀ x ∈ D.set, ∀ y ∈ D.set,
      divisionThetaNorm F A Φ x.val (y.val * divisionRay F A t) ≤ ENNReal.ofReal K) :
    (∫⁻ p : H × H, ‖a p.1 * b p.2‖ₑ * divisionThetaNorm F A Φ p.1.val
      (p.2.val * divisionRay F A t) ∂(ν).prod ν) ≤ ENNReal.ofReal (K * weightMass F A D a b) := by
  have hD : ∀ᵐ x : H ∂ν, x ∈ D.set := ae_restrict_mem D.measurableSet
  have hDD : ∀ᵐ p : H × H ∂(ν).prod ν, p ∈ D.set ×ˢ D.set := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (D.measurableSet.prod D.measurableSet)).mpr
    filter_upwards [hD] with x hx
    filter_upwards [hD] with y hy
    exact ⟨hx, hy⟩
  have hm : Measurable (fun p : H × H => ‖a p.1‖ₑ * ‖b p.2‖ₑ) :=
    (ha.comp measurable_fst).enorm.mul (hb.comp measurable_snd).enorm
  have hprod : (∫⁻ p : H × H, ‖a p.1‖ₑ * ‖b p.2‖ₑ ∂(ν).prod ν) =
      (∫⁻ x : H, ‖a x‖ₑ ∂ν) * ∫⁻ y : H, ‖b y‖ₑ ∂ν :=
    lintegral_prod_mul ha.enorm.aemeasurable hb.enorm.aemeasurable
  have hmass : ENNReal.ofReal (K * weightMass F A D a b) =
      ENNReal.ofReal K * ((∫⁻ x : H, ‖a x‖ₑ ∂ν) * ∫⁻ y : H, ‖b y‖ₑ ∂ν) := by
    rw [weightMass, ENNReal.ofReal_mul hK,
      ENNReal.ofReal_mul (integral_nonneg fun _ => norm_nonneg _),
      ofReal_integral_norm_eq_lintegral_enorm ha1, ofReal_integral_norm_eq_lintegral_enorm hb1]
  rw [hmass, ← hprod, ← lintegral_const_mul _ hm]
  apply lintegral_mono_ae
  filter_upwards [hDD] with p hp
  rw [enorm_mul, mul_comm (ENNReal.ofReal K)]
  exact mul_le_mul_right (hBound p.1 hp.1 p.2 hp.2) _

set_option maxHeartbeats 1600000 in
private theorem weightedTheta_integrand_bound {Φ : B → ℂ} {a b : H → ℂ}
    (ha : Measurable a) (hb : Measurable b) (ha1 : Integrable a ν) (hb1 : Integrable b ν)
    (t : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hBound : ∀ x ∈ D.set, ∀ y ∈ D.set,
      divisionThetaNorm F A Φ x.val (y.val * divisionRay F A t) ≤ ENNReal.ofReal K) :
    (∫⁻ p : H × H, ‖(a p.1 * b p.2) * divisionTheta F A Φ p.1.val
      (p.2.val * divisionRay F A t)‖ₑ ∂(ν).prod ν) ≤ ENNReal.ofReal (K * weightMass F A D a b) := by
  have h : ∀ p : H × H, ‖(a p.1 * b p.2) * divisionTheta F A Φ p.1.val
      (p.2.val * divisionRay F A t)‖ₑ ≤ ‖a p.1 * b p.2‖ₑ * divisionThetaNorm F A Φ p.1.val
      (p.2.val * divisionRay F A t) := fun p => by
    rw [enorm_mul]
    exact mul_le_mul_right (enorm_divisionTheta_le F A Φ _ _) _
  exact (lintegral_mono h).trans (thetaNorm_weight_bound F A D ha hb ha1 hb1 t hK hBound)

set_option maxHeartbeats 1600000 in
private theorem integrable_weightedKernel {Φ : B → ℂ} (hΦ : Continuous (rowTest F A Φ))
    {a b : H → ℂ} (ha : Measurable a) (hb : Measurable b) (ha1 : Integrable a ν)
    (hb1 : Integrable b ν) (t : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hBound : ∀ x ∈ D.set, ∀ y ∈ D.set,
      divisionThetaNorm F A Φ x.val (y.val * divisionRay F A t) ≤ ENNReal.ofReal K) :
    Integrable (fun p : H × H => (a p.1 * b p.2) * divisionTheta F A Φ p.1.val
      (p.2.val * divisionRay F A t)) ((ν).prod ν) :=
  ⟨(measurable_weightedKernel F A hΦ ha hb t).aestronglyMeasurable,
    hasFiniteIntegral_iff_enorm.mpr ((weightedTheta_integrand_bound F A D ha hb ha1 hb1 t hK
      hBound).trans_lt ENNReal.ofReal_lt_top)⟩

end Bounds

section Sliced

/-- The test function on a single scalar slice. -/
def slicedTest (Φ : B → ℂ) (t : ℝ) (h : H) : ℂ :=
  Φ (adelicUnitEquiv F A (h.val * divisionRay F A t) : B)

/-- The paired quotient coefficient on the norm-one group. -/
def slicedCoefficient (a b : H → ℂ) (h : H) : ℂ := ∫ x : H, a x * b (x * h) ∂ν

private def slicedProduct (Φ : B → ℂ) (a b : H → ℂ) (t : ℝ) (p : H × H) : ℂ :=
  slicedTest F A Φ t p.2 * (a p.1 * b (p.1 * p.2))

set_option maxHeartbeats 1600000 in
theorem measurable_slicedZeta {Φ : B → ℂ} (hΦ : Continuous (rowTest F A Φ))
    {a b : H → ℂ} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun p : ℝ × H => slicedTest F A Φ p.1 p.2 * slicedCoefficient F A D a b p.2) := by
  have hc' : Measurable (fun p : H × H => a p.2 * b (p.2 * p.1)) :=
    (ha.comp measurable_snd).mul (hb.comp (measurable_snd.mul measurable_fst))
  have hc : StronglyMeasurable (fun h : H => ∫ x : H, a x * b (x * h) ∂ν) :=
    hc'.stronglyMeasurable.integral_prod_right'
  have hs : Continuous (fun p : ℝ × H => slicedTest F A Φ p.1 p.2) :=
    (continuous_unitTest F A hΦ).comp ((continuous_subtype_val.comp continuous_snd).mul
      ((continuous_divisionRay F A).comp continuous_fst))
  exact hs.measurable.mul (hc.measurable.comp measurable_snd)

set_option maxHeartbeats 1600000 in
private theorem measurable_slicedProduct {Φ : B → ℂ} (hΦ : Continuous (rowTest F A Φ))
    {a b : H → ℂ} (ha : Measurable a) (hb : Measurable b) (t : ℝ) :
    Measurable (slicedProduct F A Φ a b t) := by
  have hs : Continuous (fun p : H × H => slicedTest F A Φ t p.2) :=
    (continuous_unitTest F A hΦ).comp
      ((continuous_subtype_val.comp continuous_snd).mul continuous_const)
  have hw : Measurable (fun p : H × H => a p.1 * b (p.1 * p.2)) :=
    (ha.comp measurable_fst).mul (hb.comp (measurable_fst.mul measurable_snd))
  exact hs.measurable.mul hw

set_option maxHeartbeats 1600000 in
private theorem slicedProduct_translate (Φ : B → ℂ) (a b : H → ℂ) (t : ℝ) (x y : H) :
    slicedProduct F A Φ a b t (x, x⁻¹ * y) =
      Φ (adelicUnitEquiv F A (x.val⁻¹ * y.val * divisionRay F A t) : B) * (a x * b y) := by
  simp only [slicedProduct, slicedTest, mul_inv_cancel_left]
  rfl

set_option maxHeartbeats 1600000 in
private theorem slicedProduct_rational (Φ : B → ℂ) (a b : H → ℂ)
    (hΓ : ∀ (q : Γr) (y : H), b (rationalNormOne F G q * y) = b y) (t : ℝ) (x y : H) (q : Γr) :
    slicedProduct F A Φ a b t (x, x⁻¹ * (rationalNormOne F G q * y)) =
      (a x * b y) * Φ (adelicUnitEquiv F A
        (x.val⁻¹ * AdelicGroupPoints.rational F G q * (y.val * divisionRay F A t)) : B) := by
  have hg : x.val⁻¹ * (rationalNormOne F G q * y).val * divisionRay F A t =
      x.val⁻¹ * AdelicGroupPoints.rational F G q * (y.val * divisionRay F A t) := by
    rw [Subgroup.coe_mul, rationalNormOne_val]
    simp only [mul_assoc]
  rw [slicedProduct_translate F A, hΓ, mul_comm (Φ _), hg]

set_option maxHeartbeats 1600000 in
private theorem slicedProduct_norm_unfold {Φ : B → ℂ} (hΦ : Continuous (rowTest F A Φ))
    {a b : H → ℂ} (ha : Measurable a) (hb : Measurable b)
    (hΓ : ∀ (q : Γr) (y : H), b (rationalNormOne F G q * y) = b y) (t : ℝ) (x : H) :
    (∫⁻ h : H, ‖slicedProduct F A Φ a b t (x, h)‖ₑ ∂μ) =
      ∫⁻ y : H, ‖a x * b y‖ₑ * divisionThetaNorm F A Φ x.val (y.val * divisionRay F A t) ∂ν := by
  have hf : Measurable (fun h : H => ‖slicedProduct F A Φ a b t (x, h)‖ₑ) :=
    ((measurable_slicedProduct F A hΦ ha hb t).comp (measurable_prodMk_left (x := x))).enorm
  have hg : Measurable (fun y : H => ‖slicedProduct F A Φ a b t (x, x⁻¹ * y)‖ₑ) :=
    hf.comp (measurePreserving_mul_left μ x⁻¹).measurable
  have h1 : (∫⁻ y : H, ‖slicedProduct F A Φ a b t (x, x⁻¹ * y)‖ₑ ∂μ) =
      ∫⁻ h : H, ‖slicedProduct F A Φ a b t (x, h)‖ₑ ∂μ :=
    lintegral_mul_left_eq_self (fun h : H => ‖slicedProduct F A Φ a b t (x, h)‖ₑ) x⁻¹
  rw [← h1, lintegral_unfold F A D hg]
  refine lintegral_congr fun y => ?_
  simp only [slicedProduct_rational F A Φ a b hΓ t x y, enorm_mul, ENNReal.tsum_mul_left,
    divisionThetaNorm]

set_option maxHeartbeats 1600000 in
private theorem slicedProduct_integral_unfold {Φ : B → ℂ} (hΦ : Continuous (rowTest F A Φ))
    {a b : H → ℂ} (ha : Measurable a) (hb : Measurable b)
    (hΓ : ∀ (q : Γr) (y : H), b (rationalNormOne F G q * y) = b y) (t : ℝ) (x : H)
    (hi : Integrable (fun h : H => slicedProduct F A Φ a b t (x, h)) μ) :
    (∫ h : H, slicedProduct F A Φ a b t (x, h) ∂μ) =
      ∫ y : H, (a x * b y) * divisionTheta F A Φ x.val (y.val * divisionRay F A t) ∂ν := by
  have e := measurePreserving_mul_left μ x⁻¹
  have hf : Measurable (fun h : H => slicedProduct F A Φ a b t (x, h)) :=
    (measurable_slicedProduct F A hΦ ha hb t).comp (measurable_prodMk_left (x := x))
  -- The compositions are elaborated without an expected type: elaborating them against the
  -- stated function creates a higher-order unification problem.
  have hg : Measurable (fun y : H => slicedProduct F A Φ a b t (x, x⁻¹ * y)) := by
    have h' := hf.comp e.measurable
    exact h'
  have hgi : Integrable (fun y : H => slicedProduct F A Φ a b t (x, x⁻¹ * y)) μ := by
    have h' := e.integrable_comp_of_integrable hi
    exact h'
  have h1 : (∫ y : H, slicedProduct F A Φ a b t (x, x⁻¹ * y) ∂μ) =
      ∫ h : H, slicedProduct F A Φ a b t (x, h) ∂μ := by
    have h' : _ = ∫ h : H, slicedProduct F A Φ a b t (x, h) ∂μ :=
      integral_mul_left_eq_self _ x⁻¹
    exact h'
  rw [← h1, integral_unfold F A D hg hgi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [slicedProduct_rational F A Φ a b hΓ t x y, tsum_mul_left, divisionTheta]

set_option maxHeartbeats 1600000 in
private theorem lintegral_slicedProduct {Φ : B → ℂ} (hΦ : Continuous (rowTest F A Φ))
    {a b : H → ℂ} (ha : Measurable a) (hb : Measurable b)
    (hΓ : ∀ (q : Γr) (y : H), b (rationalNormOne F G q * y) = b y) (t : ℝ) :
    (∫⁻ p : H × H, ‖slicedProduct F A Φ a b t p‖ₑ ∂(ν).prod μ) =
      ∫⁻ p : H × H, ‖a p.1 * b p.2‖ₑ * divisionThetaNorm F A Φ p.1.val
        (p.2.val * divisionRay F A t) ∂(ν).prod ν := by
  have hf : Measurable (fun p : H × H => ‖slicedProduct F A Φ a b t p‖ₑ) :=
    (measurable_slicedProduct F A hΦ ha hb t).enorm
  have h1 : Measurable (fun p : H × H => ‖a p.1 * b p.2‖ₑ) :=
    ((ha.comp measurable_fst).mul (hb.comp measurable_snd)).enorm
  have h2 : Measurable (fun p : H × H =>
      divisionThetaNorm F A Φ p.1.val (p.2.val * divisionRay F A t)) := by
    have h' := (measurable_thetaNormKernel F A hΦ).comp (measurable_prodMk_left (x := t))
    exact h'
  have hg : Measurable (fun p : H × H => ‖a p.1 * b p.2‖ₑ *
      divisionThetaNorm F A Φ p.1.val (p.2.val * divisionRay F A t)) := h1.mul h2
  rw [lintegral_prod _ hf.aemeasurable, lintegral_prod _ hg.aemeasurable]
  exact lintegral_congr fun x => slicedProduct_norm_unfold F A D hΦ ha hb hΓ t x

set_option maxHeartbeats 1600000 in
private theorem integrable_slicedProduct {Φ : B → ℂ} (hΦ : Continuous (rowTest F A Φ))
    {a b : H → ℂ} (ha : Measurable a) (hb : Measurable b) (ha1 : Integrable a ν)
    (hb1 : Integrable b ν) (hΓ : ∀ (q : Γr) (y : H), b (rationalNormOne F G q * y) = b y)
    (t : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hBound : ∀ x ∈ D.set, ∀ y ∈ D.set,
      divisionThetaNorm F A Φ x.val (y.val * divisionRay F A t) ≤ ENNReal.ofReal K) :
    Integrable (slicedProduct F A Φ a b t) ((ν).prod μ) :=
  ⟨(measurable_slicedProduct F A hΦ ha hb t).aestronglyMeasurable,
    hasFiniteIntegral_iff_enorm.mpr (((lintegral_slicedProduct F A D hΦ ha hb hΓ t).le.trans
      (thetaNorm_weight_bound F A D ha hb ha1 hb1 t hK hBound)).trans_lt ENNReal.ofReal_lt_top)⟩

set_option maxHeartbeats 1600000 in
private theorem slicedZeta_eq_integral (Φ : B → ℂ) (a b : H → ℂ) (t : ℝ) (h : H) :
    slicedTest F A Φ t h * slicedCoefficient F A D a b h =
      ∫ x : H, slicedProduct F A Φ a b t (x, h) ∂ν :=
  (integral_const_mul (slicedTest F A Φ t h) (fun x : H => a x * b (x * h))).symm

set_option maxHeartbeats 1600000 in
private theorem slicedZeta_integral_eq {Φ : B → ℂ} (hΦ : Continuous (rowTest F A Φ))
    {a b : H → ℂ} (ha : Measurable a) (hb : Measurable b) (ha1 : Integrable a ν)
    (hb1 : Integrable b ν) (hΓ : ∀ (q : Γr) (y : H), b (rationalNormOne F G q * y) = b y)
    (t : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hBound : ∀ x ∈ D.set, ∀ y ∈ D.set,
      divisionThetaNorm F A Φ x.val (y.val * divisionRay F A t) ≤ ENNReal.ofReal K) :
    (∫ h : H, slicedTest F A Φ t h * slicedCoefficient F A D a b h ∂μ) =
      weightedTheta F A D Φ a b t := by
  have hfi := integrable_slicedProduct F A D hΦ ha hb ha1 hb1 hΓ t hK hBound
  have hki := integrable_weightedKernel F A D hΦ ha hb ha1 hb1 t hK hBound
  have h1 : (∫ h : H, slicedTest F A Φ t h * slicedCoefficient F A D a b h ∂μ) =
      ∫ h : H, ∫ x : H, slicedProduct F A Φ a b t (x, h) ∂ν ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall (slicedZeta_eq_integral F A D Φ a b t))
  have hθ : weightedTheta F A D Φ a b t = ∫ p : H × H, (a p.1 * b p.2) *
      divisionTheta F A Φ p.1.val (p.2.val * divisionRay F A t) ∂(ν).prod ν := rfl
  rw [h1, ← integral_prod_symm _ hfi, integral_prod _ hfi, hθ, integral_prod _ hki]
  exact integral_congr_ae (hfi.prod_right_ae.mono fun x hx =>
    slicedProduct_integral_unfold F A D hΦ ha hb hΓ t x hx)

set_option maxHeartbeats 1600000 in
private theorem slicedZeta_lintegral_le {Φ : B → ℂ} (hΦ : Continuous (rowTest F A Φ))
    {a b : H → ℂ} (ha : Measurable a) (hb : Measurable b) (ha1 : Integrable a ν)
    (hb1 : Integrable b ν) (hΓ : ∀ (q : Γr) (y : H), b (rationalNormOne F G q * y) = b y)
    (t : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hBound : ∀ x ∈ D.set, ∀ y ∈ D.set,
      divisionThetaNorm F A Φ x.val (y.val * divisionRay F A t) ≤ ENNReal.ofReal K) :
    (∫⁻ h : H, ‖slicedTest F A Φ t h * slicedCoefficient F A D a b h‖ₑ ∂μ) ≤
      ENNReal.ofReal (K * weightMass F A D a b) := by
  have hle : ∀ h : H, ‖slicedTest F A Φ t h * slicedCoefficient F A D a b h‖ₑ ≤
      ∫⁻ x : H, ‖slicedProduct F A Φ a b t (x, h)‖ₑ ∂ν := fun h => by
    rw [slicedZeta_eq_integral F A D Φ a b t h]
    exact enorm_integral_le_lintegral_enorm _
  have hsym : (∫⁻ h : H, ∫⁻ x : H, ‖slicedProduct F A Φ a b t (x, h)‖ₑ ∂ν ∂μ) =
      ∫⁻ p : H × H, ‖slicedProduct F A Φ a b t p‖ₑ ∂(ν).prod μ :=
    (lintegral_prod_symm _ (measurable_slicedProduct F A hΦ ha hb t).enorm.aemeasurable).symm
  calc
    _ ≤ ∫⁻ h : H, ∫⁻ x : H, ‖slicedProduct F A Φ a b t (x, h)‖ₑ ∂ν ∂μ := lintegral_mono hle
    _ = ∫⁻ p : H × H, ‖slicedProduct F A Φ a b t p‖ₑ ∂(ν).prod μ := hsym
    _ = _ := lintegral_slicedProduct F A D hΦ ha hb hΓ t
    _ ≤ _ := thetaNorm_weight_bound F A D ha hb ha1 hb1 t hK hBound

set_option maxHeartbeats 1600000 in
/-- Absolute unfolding bounds the norm of the scalar-slice integrand. -/
theorem slicedZeta_unfold {Φ : B → ℂ} (hΦ : Continuous (rowTest F A Φ))
    {a b : H → ℂ} (ha : Measurable a) (hb : Measurable b) (ha1 : Integrable a ν)
    (hb1 : Integrable b ν) (hΓ : ∀ (q : Γr) (y : H), b (rationalNormOne F G q * y) = b y)
    (t : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hBound : ∀ x ∈ D.set, ∀ y ∈ D.set,
      divisionThetaNorm F A Φ x.val (y.val * divisionRay F A t) ≤ ENNReal.ofReal K) :
    Integrable (fun h : H => slicedTest F A Φ t h * slicedCoefficient F A D a b h) μ ∧
    (∫ h : H, slicedTest F A Φ t h * slicedCoefficient F A D a b h ∂μ) =
      weightedTheta F A D Φ a b t ∧
    (∫⁻ h : H, ‖slicedTest F A Φ t h * slicedCoefficient F A D a b h‖ₑ ∂μ) ≤
      ENNReal.ofReal (K * weightMass F A D a b) := by
  have hfi := integrable_slicedProduct F A D hΦ ha hb ha1 hb1 hΓ t hK hBound
  refine ⟨?_, slicedZeta_integral_eq F A D hΦ ha hb ha1 hb1 hΓ t hK hBound,
    slicedZeta_lintegral_le F A D hΦ ha hb ha1 hb1 hΓ t hK hBound⟩
  exact hfi.integral_prod_right.congr
    (Filter.Eventually.of_forall fun h => (slicedZeta_eq_integral F A D Φ a b t h).symm)

end Sliced

section Poisson

variable [Nontrivial A] [Algebra.IsCentral F A] [IsSimpleRing A] (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)

set_option maxHeartbeats 1600000 in
include hdiv in
theorem divisionDomain_thetaBound {Φ : B → ℂ} (hΦ : IsRowDominated F d (rowTest F A Φ))
    (r : ℝ) (hr : divisionRate F A * (reducedDegree F A : ℝ) < r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ D.set, ∀ y ∈ D.set, ∀ t : ℝ,
      divisionThetaNorm F A Φ x.val (y.val * divisionRay F A t) ≤
        ENNReal.ofReal (K * Real.exp (-(r * t))) := by
  let C : Set P := ((↑) : H → P) '' closure D.set
  have hC : IsCompact C := D.compact_closure.image continuous_subtype_val
  obtain ⟨K, hK, h⟩ := divisionThetaNorm_ray_bound F A hdiv hΦ hC hC r hr
  exact ⟨K, hK, fun x hx y hy => h x.val (mem_image_of_mem _ (subset_closure hx))
    y.val (mem_image_of_mem _ (subset_closure hy))⟩

set_option maxHeartbeats 1600000 in
include hdiv in
theorem weightedTheta_bound {Φ : B → ℂ} (hΦ : IsRowDominated F d (rowTest F A Φ))
    {a b : H → ℂ} (ha : Measurable a) (hb : Measurable b) (ha1 : Integrable a ν)
    (hb1 : Integrable b ν) (r : ℝ) (hr : divisionRate F A * (reducedDegree F A : ℝ) < r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, ‖weightedTheta F A D Φ a b t‖ ≤ K * Real.exp (-(r * t)) := by
  obtain ⟨K, hK, h⟩ := divisionDomain_thetaBound F A D hdiv hΦ r hr
  refine ⟨K * weightMass F A D a b, mul_nonneg hK (weightMass_nonneg F A D a b), fun t => ?_⟩
  have he := (enorm_integral_le_lintegral_enorm _).trans
    (weightedTheta_integrand_bound F A D ha hb ha1 hb1 t
      (mul_nonneg hK (Real.exp_pos _).le) (fun x hx y hy => h x hx y hy t))
  change ‖weightedTheta F A D Φ a b t‖ₑ ≤ _ at he
  rw [← ofReal_norm, mul_right_comm K (Real.exp (-(r * t)))] at he
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (mul_nonneg hK (weightMass_nonneg F A D a b)) (Real.exp_pos _).le)).mp he

set_option maxHeartbeats 1600000 in
include hdiv in
private theorem weightedTheta_integrable {Φ : B → ℂ}
    (hΦ : Continuous (rowTest F A Φ)) (hΦd : IsRowDominated F d (rowTest F A Φ))
    {a b : H → ℂ} (ha : Measurable a) (hb : Measurable b) (ha1 : Integrable a ν)
    (hb1 : Integrable b ν) (t : ℝ) :
    Integrable (fun p : H × H => (a p.1 * b p.2) * divisionTheta F A Φ p.1.val
      (p.2.val * divisionRay F A t)) ((ν).prod ν) := by
  obtain ⟨K, hK, h⟩ := divisionDomain_thetaBound F A D hdiv hΦd _ (lt_add_one _)
  exact integrable_weightedKernel F A D hΦ ha hb ha1 hb1 t (mul_nonneg hK (Real.exp_pos _).le)
    (fun x hx y hy => h x hx y hy t)

set_option maxHeartbeats 1600000 in
include hdiv in
private theorem weightedKernel_poisson {Φ : B → ℂ} (hΦ : IsSchwartzBruhat F A Φ)
    (a b : H → ℂ) (t : ℝ) (p : H × H) :
    (a p.1 * b p.2) * divisionTheta F A Φ p.1.val (p.2.val * divisionRay F A t) +
        (a p.1 * b p.2) * Φ 0 =
      (Real.exp (-(divisionRate F A * (reducedDegree F A : ℝ) * t)) : ℂ) *
        ((b p.2 * a p.1) * divisionTheta F A (fourier F A Φ) p.2.val
          (p.1.val * divisionRay F A (-t)) + (a p.1 * b p.2) * fourier F A Φ 0) := by
  rw [← mul_add, divisionTheta_ray_poisson F A hdiv hΦ p.1 p.2 t]
  ring

set_option maxHeartbeats 1600000 in
include hdiv in
/-- The weighted theta relation retains the zero terms on both sides. -/
theorem weightedTheta_poisson {Φ : B → ℂ} (hΦ : IsSchwartzBruhat F A Φ)
    {a b : H → ℂ} (ha : Measurable a) (hb : Measurable b) (ha1 : Integrable a ν)
    (hb1 : Integrable b ν) (t : ℝ) :
    weightedTheta F A D Φ a b t + weightPeriod F A D a b * Φ 0 =
      (Real.exp (-(divisionRate F A * (reducedDegree F A : ℝ) * t)) : ℂ) *
        (weightedTheta F A D (fourier F A Φ) b a (-t) + weightPeriod F A D a b * fourier F A Φ 0) := by
  have hw : Integrable (fun p : H × H => a p.1 * b p.2) ((ν).prod ν) := ha1.mul_prod hb1
  have hk : Integrable (fun p : H × H => (a p.1 * b p.2) *
      divisionTheta F A Φ p.1.val (p.2.val * divisionRay F A t)) ((ν).prod ν) :=
    weightedTheta_integrable F A D hdiv (rowTest_properties F A hΦ).1
      (rowTest_properties F A hΦ).2 ha hb ha1 hb1 t
  have hl : Integrable (fun p : H × H => (b p.1 * a p.2) *
      divisionTheta F A (fourier F A Φ) p.1.val (p.2.val * divisionRay F A (-t))) ((ν).prod ν) :=
    weightedTheta_integrable F A D hdiv (rowTest_fourier_properties F A hdiv hΦ).1
      (rowTest_fourier_properties F A hdiv hΦ).2 hb ha hb1 ha1 (-t)
  have hl' : Integrable (fun p : H × H => (b p.2 * a p.1) *
      divisionTheta F A (fourier F A Φ) p.2.val (p.1.val * divisionRay F A (-t))) ((ν).prod ν) :=
    hl.swap
  have hswap : weightedTheta F A D (fourier F A Φ) b a (-t) = ∫ p : H × H, (b p.2 * a p.1) *
      divisionTheta F A (fourier F A Φ) p.2.val (p.1.val * divisionRay F A (-t)) ∂(ν).prod ν :=
    (integral_prod_swap (fun p : H × H => (b p.1 * a p.2) *
      divisionTheta F A (fourier F A Φ) p.1.val (p.2.val * divisionRay F A (-t)))).symm
  have hperiod : weightPeriod F A D a b = ∫ p : H × H, a p.1 * b p.2 ∂(ν).prod ν :=
    (integral_prod_mul a b).symm
  have hθ : weightedTheta F A D Φ a b t = ∫ p : H × H, (a p.1 * b p.2) *
      divisionTheta F A Φ p.1.val (p.2.val * divisionRay F A t) ∂(ν).prod ν := rfl
  rw [hθ, hswap, hperiod, ← integral_mul_const, ← integral_mul_const,
    ← integral_add hk (hw.mul_const _), ← integral_add hl' (hw.mul_const _),
    ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (weightedKernel_poisson F A hdiv hΦ a b t))

end Poisson

end Langlands.Automorphic.DivisionZeta
