import Langlands.Global.AdelicLogHeightTranslation
import Langlands.Global.AdelicRationalQuotientL2RightAction
import Langlands.Representation.Archimedean.SmoothVectors

/-! # A weighted right action on `L²([G])`

Multiplication by `σ_{[G]}^{-m}` identifies `L²([G], σ_{[G]}^{-2m})` with `L²([G])`. In this
model the right translations of the weighted space act on `L²([G])` by
`π_m(g) F = (σ_{[G]}(· g) / σ_{[G]})^m · F(· g)`, and multiplication by `σ_{[G]}^{-m}` intertwines
the right regular representation with `π_m`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false

namespace Langlands.Global

section Multiplication

variable {X : Type*} [MeasurableSpace X] (ν : Measure X)

theorem memLp_mul_of_norm_le (h : X → ℂ) (hm : AEStronglyMeasurable h ν) (C : ℝ)
    (hC : ∀ x, ‖h x‖ ≤ C) (f : Lp ℂ 2 ν) : MemLp (fun x => h x * f x) 2 ν :=
  MemLp.of_le_mul (Lp.memLp f) (hm.mul (Lp.aestronglyMeasurable f))
    (Filter.Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))

/-- Multiplication by a bounded measurable function, as a linear map of `L²`. -/
def l2MultiplicationLinear (h : X → ℂ) (hm : AEStronglyMeasurable h ν) (C : ℝ)
    (hC : ∀ x, ‖h x‖ ≤ C) : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 ν where
  toFun f := (memLp_mul_of_norm_le ν h hm C hC f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_mul_of_norm_le ν h hm C hC (f + g)),
      Lp.coeFn_add ((memLp_mul_of_norm_le ν h hm C hC f).toLp _)
        ((memLp_mul_of_norm_le ν h hm C hC g).toLp _),
      MemLp.coeFn_toLp (memLp_mul_of_norm_le ν h hm C hC f),
      MemLp.coeFn_toLp (memLp_mul_of_norm_le ν h hm C hC g),
      Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_mul_of_norm_le ν h hm C hC (c • f)),
      Lp.coeFn_smul c ((memLp_mul_of_norm_le ν h hm C hC f).toLp _),
      MemLp.coeFn_toLp (memLp_mul_of_norm_le ν h hm C hC f), Lp.coeFn_smul c f]
      with x h1 h2 h3 h4
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul]
    ring

theorem norm_l2MultiplicationLinear_le (h : X → ℂ) (hm : AEStronglyMeasurable h ν) (C : ℝ)
    (hC : ∀ x, ‖h x‖ ≤ C) (f : Lp ℂ 2 ν) :
    ‖l2MultiplicationLinear ν h hm C hC f‖ ≤ C * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [MemLp.coeFn_toLp (memLp_mul_of_norm_le ν h hm C hC f)] with x hx
  change ‖((memLp_mul_of_norm_le ν h hm C hC f).toLp _ : X → ℂ) x‖ ≤ _
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

/-- Multiplication by a bounded measurable function on `L²`. -/
def l2Multiplication (h : X → ℂ) (hm : AEStronglyMeasurable h ν) (C : ℝ)
    (hC : ∀ x, ‖h x‖ ≤ C) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  (l2MultiplicationLinear ν h hm C hC).mkContinuous C (norm_l2MultiplicationLinear_le ν h hm C hC)

theorem coeFn_l2Multiplication (h : X → ℂ) (hm : AEStronglyMeasurable h ν) (C : ℝ)
    (hC : ∀ x, ‖h x‖ ≤ C) (f : Lp ℂ 2 ν) :
    (l2Multiplication ν h hm C hC f : X → ℂ) =ᵐ[ν] fun x => h x * f x :=
  MemLp.coeFn_toLp (memLp_mul_of_norm_le ν h hm C hC f)

theorem norm_l2Multiplication_apply_le (h : X → ℂ) (hm : AEStronglyMeasurable h ν) (C : ℝ)
    (hC : ∀ x, ‖h x‖ ≤ C) (f : Lp ℂ 2 ν) :
    ‖l2Multiplication ν h hm C hC f‖ ≤ C * ‖f‖ :=
  norm_l2MultiplicationLinear_le ν h hm C hC f

end Multiplication

section Weighted

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

open AdelicGroupPoints Langlands.GroupScheme

local notation "Q" => RationalQuotient F G
local notation "Γ" => rationalSubgroup F G
local notation "μQ" => rationalQuotientHaarMeasure F G

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem rightTranslate_eq_mk_out (g : AdelicGroupPoints F G) (y : Q) :
    LeftCosetSpace.rightTranslate Γ g y = LeftCosetSpace.mk Γ (y.out * g) := calc
  LeftCosetSpace.rightTranslate Γ g y =
      LeftCosetSpace.rightTranslate Γ g (LeftCosetSpace.mk Γ y.out) :=
    congrArg (LeftCosetSpace.rightTranslate Γ g) (Quotient.out_eq y).symm
  _ = _ := LeftCosetSpace.rightTranslate_mk Γ g y.out

variable {N : ℕ} (rho : MatrixRepresentation G (Fin N)) (m : ℕ)

/-- `σ_{[G]}^m`. -/
def heightPower (y : Q) : ℝ := rationalLogHeight F G rho y ^ m

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem one_le_heightPower (y : Q) : 1 ≤ heightPower rho m y :=
  one_le_pow₀ (one_le_rationalLogHeight rho y)

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem heightPower_pos (y : Q) : 0 < heightPower rho m y :=
  lt_of_lt_of_le one_pos (one_le_heightPower rho m y)

theorem measurable_heightPower : Measurable (heightPower rho m) :=
  (measurable_rationalLogHeight rho).pow_const m

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem heightPower_rightTranslate_le (g : AdelicGroupPoints F G) (y : Q) :
    heightPower rho m (LeftCosetSpace.rightTranslate Γ g y) ≤
      (1 + logHeightShift rho g) ^ m * heightPower rho m y := by
  rw [rightTranslate_eq_mk_out]
  unfold heightPower
  have h1 := rationalLogHeight_mk_mul_le rho y.out g
  rw [show LeftCosetSpace.mk Γ y.out = y from Quotient.out_eq y] at h1
  have hσ := one_le_rationalLogHeight rho y
  have hc := logHeightShift_nonneg rho g
  have h0 : 0 ≤ rationalLogHeight F G rho (LeftCosetSpace.mk Γ (y.out * g)) :=
    zero_le_one.trans (one_le_rationalLogHeight rho _)
  calc rationalLogHeight F G rho (LeftCosetSpace.mk Γ (y.out * g)) ^ m
      ≤ ((1 + logHeightShift rho g) * rationalLogHeight F G rho y) ^ m :=
        pow_le_pow_left₀ h0 (by nlinarith) m
    _ = _ := mul_pow _ _ _

/-- `σ_{[G]}^{-m}` as a complex function. -/
def heightInverse (y : Q) : ℂ := ((heightPower rho m y)⁻¹ : ℝ)

theorem measurable_heightInverse : Measurable (heightInverse rho m) :=
  Complex.measurable_ofReal.comp (measurable_heightPower rho m).inv

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem norm_heightInverse_le (y : Q) : ‖heightInverse rho m y‖ ≤ 1 := by
  unfold heightInverse
  rw [Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (heightPower_pos rho m y)]
  exact inv_le_one_of_one_le₀ (one_le_heightPower rho m y)

/-- Multiplication by `σ_{[G]}^{-m}` on `L²([G])`. -/
def heightInverseMultiplication : Lp ℂ 2 μQ →L[ℂ] Lp ℂ 2 μQ :=
  l2Multiplication μQ (heightInverse rho m)
    (measurable_heightInverse rho m).aestronglyMeasurable 1 (norm_heightInverse_le rho m)

theorem coeFn_heightInverseMultiplication (f : Lp ℂ 2 μQ) :
    (heightInverseMultiplication rho m f : Q → ℂ) =ᵐ[μQ] fun y => heightInverse rho m y * f y :=
  coeFn_l2Multiplication μQ (heightInverse rho m)
    (measurable_heightInverse rho m).aestronglyMeasurable 1 (norm_heightInverse_le rho m) f

/-- The ratio `σ_{[G]}(y g)^m / σ_{[G]}(y)^m`. -/
def heightRatio (g : AdelicGroupPoints F G) (y : Q) : ℂ :=
  ((heightPower rho m (LeftCosetSpace.rightTranslate Γ g y) / heightPower rho m y : ℝ) : ℂ)

theorem measurable_heightRatio (g : AdelicGroupPoints F G) : Measurable (heightRatio rho m g) :=
  Complex.measurable_ofReal.comp
    (((measurable_heightPower rho m).comp (LeftCosetSpace.continuous_rightTranslate Γ g).measurable).div
      (measurable_heightPower rho m))

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem norm_heightRatio_le (g : AdelicGroupPoints F G) (y : Q) :
    ‖heightRatio rho m g y‖ ≤ (1 + logHeightShift rho g) ^ m := by
  unfold heightRatio
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (heightPower_pos rho m _)
    (heightPower_pos rho m y)), div_le_iff₀ (heightPower_pos rho m y)]
  exact heightPower_rightTranslate_le rho m g y

end Weighted

section JointContinuity

variable {Gp : Type*} [TopologicalSpace Gp] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A locally bounded family of operators that is continuous on a dense set of vectors is
jointly continuous. -/
theorem continuous_apply_of_locallyBounded_of_dense (π : Gp → (E →L[ℂ] E))
    (hbound : ∀ g₀, ∃ U ∈ nhds g₀, ∃ C : ℝ, ∀ g ∈ U, ‖π g‖ ≤ C)
    (D : Set E) (hD : Dense D) (hcont : ∀ d ∈ D, Continuous fun g => π g d) :
    Continuous fun p : Gp × E => π p.1 p.2 := by
  refine continuous_iff_continuousAt.mpr fun ⟨g₀, x₀⟩ => ?_
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨U, hU, C, hC⟩ := hbound g₀
  set C' := max C 0 + 1 with hC'
  have hC'pos : 0 < C' := by positivity
  have hCU : ∀ g ∈ U, ‖π g‖ ≤ C' := fun g hg =>
    (hC g hg).trans ((le_max_left C 0).trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨d, hd, hdD⟩ := Metric.dense_iff.mp hD x₀ (ε / (4 * C')) (by positivity)
  have hd' : ‖x₀ - d‖ < ε / (4 * C') := by
    rw [norm_sub_rev, ← dist_eq_norm]; exact Metric.mem_ball.mp hd
  have hcd := (hcont d hdD).continuousAt (x := g₀)
  rw [ContinuousAt, Metric.tendsto_nhds] at hcd
  have hev1 := hcd (ε / 4) (by positivity)
  have hev2 : ∀ᶠ p : Gp × E in nhds (g₀, x₀), p.1 ∈ U :=
    continuous_fst.continuousAt.eventually_mem hU
  have hev3 : ∀ᶠ p : Gp × E in nhds (g₀, x₀), p.2 ∈ Metric.ball x₀ (ε / (4 * C')) :=
    continuous_snd.continuousAt.eventually_mem (Metric.ball_mem_nhds x₀ (by positivity))
  filter_upwards [continuous_fst.continuousAt.eventually hev1, hev2, hev3] with p h1 h2 h3
  have hg₀ : ‖π g₀‖ ≤ C' := hCU g₀ (mem_of_mem_nhds hU)
  have hp : ‖π p.1‖ ≤ C' := hCU p.1 h2
  rw [Metric.mem_ball] at h3
  rw [dist_eq_norm] at h1 h3 ⊢
  have hsplit : π p.1 p.2 - π g₀ x₀ =
      π p.1 (p.2 - d) + (π p.1 d - π g₀ d) + π g₀ (d - x₀) := by
    simp only [map_sub]; abel
  rw [hsplit]
  have e1 : ‖π p.1 (p.2 - d)‖ ≤ C' * (ε / (4 * C') + ε / (4 * C')) := by
    calc ‖π p.1 (p.2 - d)‖ ≤ ‖π p.1‖ * ‖p.2 - d‖ := (π p.1).le_opNorm _
      _ ≤ C' * (ε / (4 * C') + ε / (4 * C')) := by
        apply mul_le_mul hp _ (norm_nonneg _) hC'pos.le
        calc ‖p.2 - d‖ = ‖(p.2 - x₀) + (x₀ - d)‖ := by abel_nf
          _ ≤ ‖p.2 - x₀‖ + ‖x₀ - d‖ := norm_add_le _ _
          _ ≤ _ := add_le_add h3.le hd'.le
  have e3 : ‖π g₀ (d - x₀)‖ ≤ C' * (ε / (4 * C')) := by
    calc ‖π g₀ (d - x₀)‖ ≤ ‖π g₀‖ * ‖d - x₀‖ := (π g₀).le_opNorm _
      _ ≤ C' * (ε / (4 * C')) := by
        apply mul_le_mul hg₀ _ (norm_nonneg _) hC'pos.le
        rw [norm_sub_rev]; exact hd'.le
  have hfrac : C' * (ε / (4 * C')) = ε / 4 := by field_simp
  calc ‖π p.1 (p.2 - d) + (π p.1 d - π g₀ d) + π g₀ (d - x₀)‖
      ≤ ‖π p.1 (p.2 - d)‖ + ‖π p.1 d - π g₀ d‖ + ‖π g₀ (d - x₀)‖ := norm_add₃_le
    _ < C' * (ε / (4 * C') + ε / (4 * C')) + ε / 4 + C' * (ε / (4 * C')) := by
        linarith
    _ = ε := by rw [mul_add, hfrac]; ring

end JointContinuity

section WeightedAction

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

open AdelicGroupPoints Langlands.GroupScheme

local notation "Q" => RationalQuotient F G
local notation "Γ" => rationalSubgroup F G
local notation "μQ" => rationalQuotientHaarMeasure F G

variable {N : ℕ} (rho : MatrixRepresentation G (Fin N)) (m : ℕ) (hG : IsConnectedReductive G)

include hG in
theorem measurePreserving_rightTranslate_of_reductive (g : AdelicGroupPoints F G) :
    MeasurePreserving (LeftCosetSpace.rightTranslate Γ g) μQ μQ := by
  let := (adelicHaarUnimodularity.{0}).2 F G hG
  exact measurePreserving_rightTranslate_rationalQuotientHaarMeasure F G g

theorem coeFn_rightAction (g : AdelicGroupPoints F G) (f : Lp ℂ 2 μQ) :
    (rationalQuotientL2RightAction hG g f : Q → ℂ) =ᵐ[μQ]
      fun y => f (LeftCosetSpace.rightTranslate Γ g y) := by
  filter_upwards [coeFn_rationalQuotientL2RightAction hG g f] with y hy
  rw [hy, rightTranslate_eq_mk_out]

/-- `π_m(g) F = (σ_{[G]}(· g) / σ_{[G]})^m F(· g)`. -/
def weightedRightOperator (g : AdelicGroupPoints F G) : Lp ℂ 2 μQ →L[ℂ] Lp ℂ 2 μQ :=
  (l2Multiplication μQ (heightRatio rho m g)
    (measurable_heightRatio rho m g).aestronglyMeasurable
    ((1 + logHeightShift rho g) ^ m) (norm_heightRatio_le rho m g)).comp
    (rationalQuotientL2RightAction hG g)

theorem coeFn_weightedRightOperator (g : AdelicGroupPoints F G) (f : Lp ℂ 2 μQ) :
    (weightedRightOperator rho m hG g f : Q → ℂ) =ᵐ[μQ]
      fun y => heightRatio rho m g y * f (LeftCosetSpace.rightTranslate Γ g y) := by
  filter_upwards [coeFn_l2Multiplication μQ (heightRatio rho m g)
      (measurable_heightRatio rho m g).aestronglyMeasurable
      ((1 + logHeightShift rho g) ^ m) (norm_heightRatio_le rho m g)
      (rationalQuotientL2RightAction hG g f), coeFn_rightAction hG g f] with y h1 h2
  rw [weightedRightOperator, ContinuousLinearMap.comp_apply, h1, h2]

theorem norm_weightedRightOperator_le (g : AdelicGroupPoints F G) :
    ‖weightedRightOperator rho m hG g‖ ≤ (1 + logHeightShift rho g) ^ m := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (pow_nonneg (by linarith [logHeightShift_nonneg rho g]) m) fun f => ?_
  rw [weightedRightOperator, ContinuousLinearMap.comp_apply]
  refine (norm_l2Multiplication_apply_le μQ _ _ _ _ _).trans_eq ?_
  rw [norm_rationalQuotientL2RightAction]

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem heightRatio_one (y : Q) : heightRatio rho m 1 y = 1 := by
  unfold heightRatio
  rw [LeftCosetSpace.rightTranslate_one, div_self (heightPower_pos rho m y).ne']
  simp

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem heightRatio_mul (g g' : AdelicGroupPoints F G) (y : Q) :
    heightRatio rho m (g * g') y =
      heightRatio rho m g y * heightRatio rho m g' (LeftCosetSpace.rightTranslate Γ g y) := by
  unfold heightRatio
  rw [← LeftCosetSpace.rightTranslate_mul]
  have h1 : (heightPower rho m y : ℂ) ≠ 0 := by exact_mod_cast (heightPower_pos rho m y).ne'
  have h2 : (heightPower rho m (LeftCosetSpace.rightTranslate Γ g y) : ℂ) ≠ 0 := by
    exact_mod_cast (heightPower_pos rho m _).ne'
  push_cast
  field_simp

/-- The weighted right action `π_m` as a representation. -/
def weightedRightAction : AdelicGroupPoints F G →* (Lp ℂ 2 μQ →L[ℂ] Lp ℂ 2 μQ) where
  toFun g := weightedRightOperator rho m hG g
  map_one' := by
    ext f : 1
    apply Lp.ext
    filter_upwards [coeFn_weightedRightOperator rho m hG 1 f] with y hy
    rw [hy, heightRatio_one, LeftCosetSpace.rightTranslate_one, one_mul]
    rfl
  map_mul' g g' := by
    ext f : 1
    apply Lp.ext
    have hqmp := (measurePreserving_rightTranslate_of_reductive hG g).quasiMeasurePreserving
    filter_upwards [coeFn_weightedRightOperator rho m hG (g * g') f,
      coeFn_weightedRightOperator rho m hG g (weightedRightOperator rho m hG g' f),
      hqmp.ae_eq_comp (coeFn_weightedRightOperator rho m hG g' f)] with y h1 h2 h3
    change _ = (weightedRightOperator rho m hG g (weightedRightOperator rho m hG g' f) : Q → ℂ) y
    rw [h1, h2]
    simp only [Function.comp_apply] at h3
    rw [h3, heightRatio_mul, ← LeftCosetSpace.rightTranslate_mul, mul_assoc]

theorem weightedRightAction_apply (g : AdelicGroupPoints F G) :
    weightedRightAction rho m hG g = weightedRightOperator rho m hG g := rfl

/-- Multiplication by `σ_{[G]}^{-m}` intertwines the right regular representation with `π_m`. -/
theorem heightInverseMultiplication_rightAction (g : AdelicGroupPoints F G) (f : Lp ℂ 2 μQ) :
    heightInverseMultiplication rho m (rationalQuotientL2RightAction hG g f) =
      weightedRightAction rho m hG g (heightInverseMultiplication rho m f) := by
  apply Lp.ext
  have hqmp := (measurePreserving_rightTranslate_of_reductive hG g).quasiMeasurePreserving
  filter_upwards [coeFn_heightInverseMultiplication rho m (rationalQuotientL2RightAction hG g f),
    coeFn_rightAction hG g f,
    coeFn_weightedRightOperator rho m hG g (heightInverseMultiplication rho m f),
    hqmp.ae_eq_comp (coeFn_heightInverseMultiplication rho m f)] with y h1 h2 h3 h4
  rw [weightedRightAction_apply, h1, h2, h3]
  simp only [Function.comp_apply] at h4
  rw [h4, ← mul_assoc]
  congr 1
  unfold heightRatio heightInverse
  have h5 : (heightPower rho m y : ℂ) ≠ 0 := by exact_mod_cast (heightPower_pos rho m y).ne'
  have h6 : (heightPower rho m (LeftCosetSpace.rightTranslate Γ g y) : ℂ) ≠ 0 := by
    exact_mod_cast (heightPower_pos rho m _).ne'
  push_cast
  field_simp

theorem heightInverseMultiplication_injective :
    Function.Injective (heightInverseMultiplication rho m) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  rw [Lp.eq_zero_iff_ae_eq_zero] at hf ⊢
  filter_upwards [hf, coeFn_heightInverseMultiplication rho m f] with y h1 h2
  rw [h1] at h2
  have hne : heightInverse rho m y ≠ 0 := by
    unfold heightInverse
    exact_mod_cast (inv_pos.mpr (heightPower_pos rho m y)).ne'
  rcases mul_eq_zero.mp h2.symm with h | h
  · exact absurd h hne
  · exact h

theorem denseRange_heightInverseMultiplication :
    DenseRange (heightInverseMultiplication rho m) := by
  have hK : (LinearMap.range (heightInverseMultiplication rho m).toLinearMap).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro G hG
    have h0 : inner ℂ (heightInverseMultiplication rho m G) G = 0 :=
      (Submodule.mem_orthogonal _ _).mp hG _ (LinearMap.mem_range_self _ G)
    rw [MeasureTheory.L2.inner_def] at h0
    have hint := MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (heightInverseMultiplication rho m G) G
    have hre : ∫ a, (inner ℂ ((heightInverseMultiplication rho m G : Q → ℂ) a)
        ((G : Q → ℂ) a)).re ∂μQ = 0 := by
      calc ∫ a, (inner ℂ ((heightInverseMultiplication rho m G : Q → ℂ) a)
            ((G : Q → ℂ) a)).re ∂μQ
          = ∫ a, RCLike.re (inner ℂ ((heightInverseMultiplication rho m G : Q → ℂ) a)
            ((G : Q → ℂ) a)) ∂μQ := rfl
        _ = RCLike.re (∫ a, inner ℂ ((heightInverseMultiplication rho m G : Q → ℂ) a)
            ((G : Q → ℂ) a) ∂μQ) := integral_re hint
        _ = 0 := by rw [h0]; simp
    have hae : ∀ᵐ a ∂μQ, (inner ℂ ((heightInverseMultiplication rho m G : Q → ℂ) a)
        ((G : Q → ℂ) a)).re = (heightPower rho m a)⁻¹ * ‖(G : Q → ℂ) a‖ ^ 2 := by
      filter_upwards [coeFn_heightInverseMultiplication rho m G] with a ha
      rw [ha]
      unfold heightInverse
      rw [RCLike.inner_apply, map_mul, Complex.conj_ofReal, mul_left_comm, Complex.mul_conj,
        ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hnonneg : 0 ≤ᵐ[μQ] fun a => (inner ℂ ((heightInverseMultiplication rho m G : Q → ℂ) a)
        ((G : Q → ℂ) a)).re := by
      filter_upwards [hae] with a ha
      rw [Pi.zero_apply, ha]
      exact mul_nonneg (inv_nonneg.mpr (heightPower_pos rho m a).le) (sq_nonneg _)
    have hzero := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint.re).mp hre
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [hzero, hae] with a h1 h2
    rw [h2, Pi.zero_apply] at h1
    have hpos := inv_pos.mpr (heightPower_pos rho m a)
    have : ‖(G : Q → ℂ) a‖ ^ 2 = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h hpos.ne'
      · exact h
    simpa using this
  have hset : Set.range (heightInverseMultiplication rho m) =
      (LinearMap.range (heightInverseMultiplication rho m).toLinearMap : Set (Lp ℂ 2 μQ)) := by
    rw [LinearMap.coe_range]; rfl
  rw [DenseRange, hset, Submodule.dense_iff_topologicalClosure_eq_top]
  exact hK

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem continuous_logHeightShift : Continuous (logHeightShift rho) := by
  have hh : Continuous (RepresentationGrowth.adelicHeight F G rho) := by
    have heq : RepresentationGrowth.adelicHeight F G rho = fun g =>
        (N : ℝ) ^ (∑ v : NumberField.InfinitePlace F, v.mult) *
          RepresentationGrowth.adelicSourceNorm F G rho g :=
      funext fun g => RepresentationGrowth.adelicHeight_eq_scalar_mul_sourceNorm F G rho g
    rw [heq]
    exact continuous_const.mul (continuous_adelicSourceNorm rho)
  exact (continuous_const.max hh).log fun g => (lt_max_of_lt_left one_pos).ne'

theorem continuous_rightAction_apply (f : Lp ℂ 2 μQ) :
    Continuous fun g : AdelicGroupPoints F G => rationalQuotientL2RightAction hG g f := by
  have h := continuous_rationalQuotientL2RightAction hG
  have hp : Continuous fun g : AdelicGroupPoints F G => ((g, f) : AdelicGroupPoints F G × Lp ℂ 2 μQ) :=
    Continuous.prodMk_left f
  have h2 := h.comp hp
  exact h2

/-- `π_m` is jointly continuous. -/
theorem isContinuousRepresentation_weightedRightAction :
    Langlands.Archimedean.IsContinuousRepresentation (weightedRightAction rho m hG) := by
  have hbound : ∀ g₀ : AdelicGroupPoints F G, ∃ U ∈ nhds g₀, ∃ C : ℝ,
      ∀ g ∈ U, ‖weightedRightAction rho m hG g‖ ≤ C := by
    intro g₀
    refine ⟨{g | logHeightShift rho g < logHeightShift rho g₀ + 1},
      (isOpen_lt (continuous_logHeightShift rho) continuous_const).mem_nhds (by simp),
      (2 + logHeightShift rho g₀) ^ m, fun g hg => ?_⟩
    have hg' : logHeightShift rho g < logHeightShift rho g₀ + 1 := hg
    refine (norm_weightedRightOperator_le rho m hG g).trans ?_
    exact pow_le_pow_left₀ (by linarith [logHeightShift_nonneg rho g]) (by linarith) m
  have hcont : ∀ d ∈ Set.range (heightInverseMultiplication rho m),
      Continuous fun g => weightedRightAction rho m hG g d := by
    rintro _ ⟨f, rfl⟩
    have heq : (fun g => weightedRightAction rho m hG g (heightInverseMultiplication rho m f)) =
        fun g => heightInverseMultiplication rho m (rationalQuotientL2RightAction hG g f) :=
      funext fun g => (heightInverseMultiplication_rightAction rho m hG g f).symm
    rw [heq]
    exact (heightInverseMultiplication rho m).continuous.comp (continuous_rightAction_apply hG f)
  have key := continuous_apply_of_locallyBounded_of_dense (Gp := AdelicGroupPoints F G)
    (E := Lp ℂ 2 μQ) (fun g => weightedRightAction rho m hG g) hbound _
    (denseRange_heightInverseMultiplication rho m) hcont
  exact key

end WeightedAction

end Langlands.Global
