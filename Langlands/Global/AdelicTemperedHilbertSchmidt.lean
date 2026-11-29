import Langlands.Global.AdelicTemperedCoefficients
import Langlands.Analysis.HilbertSchmidtEvaluationProof
import Langlands.Representation.Unitary.IntegratedTranslationPointwiseProof
import Langlands.Representation.Unitary.IntegratedOperator

/-! # Hilbert–Schmidt smoothing into the weighted space

If `∫_{[G]} #{q ∈ G(F) : x⁻¹ q x ∈ C} σ_{[G]}^{-2m} < ∞` for every compact `C`, then for every
bounded measurable compactly supported `φ` the operator `f ↦ σ_{[G]}^{-m} R(φ) f` on `L²([G])` is
Hilbert–Schmidt. The evaluation of `σ_{[G]}^{-m} R(φ) f` at `y` is
`σ_{[G]}(y)^{-m} ∫ φ(x⁻¹ b) f(G(F) b) db` with `x = y.out`, a functional of norm at most
`σ_{[G]}(y)^{-m} ‖φ‖₂ #{q ∈ G(F) : q ∈ x K K⁻¹ x⁻¹}^{1/2}` for `K` the support of `φ`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal Pointwise

set_option autoImplicit false

namespace Langlands.Global

open AdelicGroupPoints Langlands.GroupScheme

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "Q" => RationalQuotient F G
local notation "Γ" => rationalSubgroup F G
local notation "μQ" => rationalQuotientHaarMeasure F G
local notation "haarA" => (Measure.haar : Measure (AdelicGroupPoints F G))

/-- The projection `G(𝔸) → [G]` pulls null sets back to null sets. -/
theorem quasiMeasurePreserving_mk :
    QuasiMeasurePreserving (LeftCosetSpace.mk Γ) haarA μQ := by
  refine ⟨LeftCosetSpace.measurable_mk Γ, Measure.AbsolutelyContinuous.mk fun N hN hμN => ?_⟩
  rw [Measure.map_apply (LeftCosetSpace.measurable_mk Γ) hN]
  have hs := LeftCosetSpace.isFundamentalDomain Γ (isDiscrete_rationalSubgroup F G) haarA
  rw [rationalQuotientHaarMeasure_eq F G hs, LeftCosetSpace.quotientMeasure_apply _ _ _ hN] at hμN
  refine hs.measure_zero_of_invariant _ (fun r => ?_) hμN
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  simp only [Set.mem_preimage]
  rw [Subgroup.smul_def, smul_eq_mul, LeftCosetSpace.mk_subgroup_mul]

theorem encard_rational_mul_inv_ne_top {C : Set (AdelicGroupPoints F G)} (hC : IsCompact C) :
    ((({q : Γ | (q : AdelicGroupPoints F G) ∈ C * C⁻¹}.encard : ℕ∞) : ℝ≥0∞)) ≠ ∞ := by
  have h := (finite_rationalSubgroup_mem (F := F) (G := G) (hC.mul hC.inv)).encard_lt_top
  exact ENat.toENNReal_ne_top.mpr h.ne

theorem memLp_pullback {C : Set (AdelicGroupPoints F G)} (hC : IsCompact C) (z : Lp ℂ 2 μQ) :
    MemLp (C.indicator fun b => z (LeftCosetSpace.mk Γ b)) 2 haarA :=
  (eLpNorm_pullback_le_encard hC.measurableSet z).trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (encard_rational_mul_inv_ne_top hC))
    (Lp.eLpNorm_lt_top z))

/-- Pullback to `G(𝔸)` followed by restriction to a compact set, as a linear map. -/
def pullbackLinear {C : Set (AdelicGroupPoints F G)} (hC : IsCompact C) :
    Lp ℂ 2 μQ →ₗ[ℂ] Lp ℂ 2 haarA where
  toFun z := (memLp_pullback hC z).toLp _
  map_add' z w := by
    apply Lp.ext
    have hq := quasiMeasurePreserving_mk (F := F) (G := G)
    filter_upwards [MemLp.coeFn_toLp (memLp_pullback hC (z + w)),
      Lp.coeFn_add ((memLp_pullback hC z).toLp _) ((memLp_pullback hC w).toLp _),
      MemLp.coeFn_toLp (memLp_pullback hC z), MemLp.coeFn_toLp (memLp_pullback hC w),
      hq.ae_eq_comp (Lp.coeFn_add z w)] with b h1 h2 h3 h4 h5
    simp only [Function.comp_apply] at h5
    rw [h1, h2, Pi.add_apply, h3, h4]
    by_cases hb : b ∈ C
    · simp only [Set.indicator_of_mem hb]
      rw [h5, Pi.add_apply]
    · simp only [Set.indicator_of_notMem hb, add_zero]
  map_smul' a z := by
    apply Lp.ext
    have hq := quasiMeasurePreserving_mk (F := F) (G := G)
    filter_upwards [MemLp.coeFn_toLp (memLp_pullback hC (a • z)),
      Lp.coeFn_smul a ((memLp_pullback hC z).toLp _),
      MemLp.coeFn_toLp (memLp_pullback hC z), hq.ae_eq_comp (Lp.coeFn_smul a z)]
      with b h1 h2 h3 h4
    simp only [Function.comp_apply] at h4
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3]
    by_cases hb : b ∈ C
    · simp only [Set.indicator_of_mem hb]
      rw [h4, Pi.smul_apply]
    · simp only [Set.indicator_of_notMem hb, smul_zero]

theorem norm_pullbackLinear_le {C : Set (AdelicGroupPoints F G)} (hC : IsCompact C)
    (z : Lp ℂ 2 μQ) :
    ‖pullbackLinear hC z‖ ≤
      ((((({q : Γ | (q : AdelicGroupPoints F G) ∈ C * C⁻¹}.encard : ℕ∞) : ℝ≥0∞)) ^
        (1 / 2 : ℝ)).toReal) * ‖z‖ := by
  change ‖(memLp_pullback hC z).toLp _‖ ≤ _
  rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (encard_rational_mul_inv_ne_top hC)) (Lp.eLpNorm_lt_top z).ne)
    (eLpNorm_pullback_le_encard hC.measurableSet z)

/-- The bounded pullback operator. -/
def pullbackOp {C : Set (AdelicGroupPoints F G)} (hC : IsCompact C) :
    Lp ℂ 2 μQ →L[ℂ] Lp ℂ 2 haarA :=
  (pullbackLinear hC).mkContinuous _ (norm_pullbackLinear_le hC)

theorem coeFn_pullbackOp {C : Set (AdelicGroupPoints F G)} (hC : IsCompact C) (z : Lp ℂ 2 μQ) :
    (pullbackOp hC z : AdelicGroupPoints F G → ℂ) =ᵐ[haarA]
      C.indicator fun b => z (LeftCosetSpace.mk Γ b) :=
  MemLp.coeFn_toLp (memLp_pullback hC z)

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem tsum_conj_out (f : AdelicGroupPoints F G → ℝ≥0∞) (x : AdelicGroupPoints F G) :
    ∑' q : Γ, f ((LeftCosetSpace.mk Γ x).out⁻¹ * (q : AdelicGroupPoints F G) *
      (LeftCosetSpace.mk Γ x).out) = ∑' q : Γ, f (x⁻¹ * (q : AdelicGroupPoints F G) * x) := by
  obtain ⟨q₀, hq₀, hout⟩ := out_mk_eq_rational_mul (F := F) (G := G) x
  rw [hout]
  set r : Γ := ⟨q₀, hq₀⟩
  have := (MulAut.conj r⁻¹).toEquiv.tsum_eq
    (fun q : Γ => f (x⁻¹ * (q : AdelicGroupPoints F G) * x))
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply, inv_inv,
    Subgroup.coe_mul, Subgroup.coe_inv] at this
  rw [← this]
  refine tsum_congr fun q => ?_
  congr 1
  rw [show (r : AdelicGroupPoints F G) = q₀ from rfl]
  group

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem encard_conj_eq_tsum (C : Set (AdelicGroupPoints F G)) (x : AdelicGroupPoints F G) :
    ((({q : AdelicGroupPoints F G | q ∈ Γ ∧ x⁻¹ * q * x ∈ C}.encard : ℕ∞) : ℝ≥0∞)) =
      ∑' q : Γ, C.indicator (1 : AdelicGroupPoints F G → ℝ≥0∞)
        (x⁻¹ * (q : AdelicGroupPoints F G) * x) := by
  classical
  have himg : {q : AdelicGroupPoints F G | q ∈ Γ ∧ x⁻¹ * q * x ∈ C} =
      ((↑) : Γ → AdelicGroupPoints F G) '' {q : Γ | x⁻¹ * (q : AdelicGroupPoints F G) * x ∈ C} := by
    ext q
    constructor
    · rintro ⟨hq, hqC⟩
      exact ⟨⟨q, hq⟩, hqC, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r.2, hr⟩
  rw [himg, Subtype.val_injective.encard_image, ← ENNReal.tsum_set_one,
    show (∑' _ : {q : Γ | x⁻¹ * (q : AdelicGroupPoints F G) * x ∈ C}, (1 : ℝ≥0∞)) =
      ∑' q : {q : Γ | x⁻¹ * (q : AdelicGroupPoints F G) * x ∈ C}, (1 : Γ → ℝ≥0∞) q from rfl,
    tsum_subtype]
  refine tsum_congr fun q => ?_
  by_cases hq : x⁻¹ * (q : AdelicGroupPoints F G) * x ∈ C
  · rw [Set.indicator_of_mem (show q ∈ {q : Γ | x⁻¹ * (q : AdelicGroupPoints F G) * x ∈ C}
      from hq), Set.indicator_of_mem hq, Pi.one_apply, Pi.one_apply]
  · rw [Set.indicator_of_notMem (show q ∉ {q : Γ | x⁻¹ * (q : AdelicGroupPoints F G) * x ∈ C}
      from hq), Set.indicator_of_notMem hq]

/-- The conjugation count is measurable on `[G]`. -/
theorem measurable_conjugationCount {C : Set (AdelicGroupPoints F G)} (hC : IsClosed C) :
    Measurable fun y : Q =>
      ((({q : AdelicGroupPoints F G | q ∈ Γ ∧ y.out⁻¹ * q * y.out ∈ C}.encard : ℕ∞) : ℝ≥0∞)) := by
  have : Countable Γ := LeftCosetSpace.countable_of_isDiscrete _ (isDiscrete_rationalSubgroup F G)
  refine measurable_from_quotient.mpr ?_
  have he : ((fun y : Q =>
      ((({q : AdelicGroupPoints F G | q ∈ Γ ∧ y.out⁻¹ * q * y.out ∈ C}.encard : ℕ∞) : ℝ≥0∞))) ∘
        Quotient.mk'') = fun x => ∑' q : Γ, C.indicator (1 : AdelicGroupPoints F G → ℝ≥0∞)
          (x⁻¹ * (q : AdelicGroupPoints F G) * x) := by
    funext x
    simp only [Function.comp_apply]
    rw [encard_conj_eq_tsum]
    exact tsum_conj_out (fun b => C.indicator 1 b) x
  rw [he]
  refine Measurable.tsum fun q => ?_
  exact (measurable_const.indicator hC.measurableSet).comp
    ((continuous_inv.mul continuous_const).mul continuous_id).measurable

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem mem_translate_mul_inv_iff (K : Set (AdelicGroupPoints F G)) (x q : AdelicGroupPoints F G) :
    q ∈ ((x * ·) '' K) * ((x * ·) '' K)⁻¹ ↔ x⁻¹ * q * x ∈ K * K⁻¹ := by
  simp only [Set.mem_mul, Set.mem_inv, Set.mem_image]
  constructor
  · rintro ⟨a, ⟨k₁, hk₁, rfl⟩, c, ⟨k₂, hk₂, hc⟩, rfl⟩
    refine ⟨k₁, hk₁, k₂⁻¹, by rwa [inv_inv], ?_⟩
    have hc' : c = (x * k₂)⁻¹ := by rw [hc, inv_inv]
    rw [hc']
    group
  · rintro ⟨k₁, hk₁, d, hd, he⟩
    refine ⟨x * k₁, ⟨k₁, hk₁, rfl⟩, d * x⁻¹, ⟨d⁻¹, hd, by group⟩, ?_⟩
    calc x * k₁ * (d * x⁻¹) = x * (k₁ * d) * x⁻¹ := by group
      _ = x * (x⁻¹ * q * x) * x⁻¹ := by rw [he]
      _ = q := by group

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem encard_translate_mul_inv (K : Set (AdelicGroupPoints F G)) (x : AdelicGroupPoints F G) :
    ((({q : Γ | (q : AdelicGroupPoints F G) ∈ ((x * ·) '' K) * ((x * ·) '' K)⁻¹}.encard : ℕ∞) :
      ℝ≥0∞)) =
      ((({q : AdelicGroupPoints F G | q ∈ Γ ∧ x⁻¹ * q * x ∈ K * K⁻¹}.encard : ℕ∞) : ℝ≥0∞)) := by
  have himg : {q : AdelicGroupPoints F G | q ∈ Γ ∧ x⁻¹ * q * x ∈ K * K⁻¹} =
      ((↑) : Γ → AdelicGroupPoints F G) ''
        {q : Γ | (q : AdelicGroupPoints F G) ∈ ((x * ·) '' K) * ((x * ·) '' K)⁻¹} := by
    ext q
    constructor
    · rintro ⟨hq, hqC⟩
      exact ⟨⟨q, hq⟩, (mem_translate_mul_inv_iff K x q).mpr hqC, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r.2, (mem_translate_mul_inv_iff K x r).mp hr⟩
  rw [himg, Subtype.val_injective.encard_image]

/-- If `∫_{[G]} #{q ∈ G(F) : x⁻¹ q x ∈ C} σ_{[G]}^{-2m} < ∞` for every compact `C`, then
`f ↦ σ_{[G]}^{-m} R(φ) f` is Hilbert–Schmidt on `L²([G])` for every bounded measurable compactly
supported `φ`. -/
theorem isHilbertSchmidt_heightInverse_integrated (hG : IsConnectedReductive G) {N : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (m : ℕ)
    (hm : ∀ C : Set (AdelicGroupPoints F G), IsCompact C →
      ∫⁻ y, (({q : AdelicGroupPoints F G | q ∈ Γ ∧ y.out⁻¹ * q * y.out ∈ C}.encard : ℕ∞) :
          ℝ≥0∞) * ENNReal.ofReal ((rationalLogHeight F G rho y ^ (2 * m))⁻¹) ∂μQ < ∞)
    (φ : AdelicGroupPoints F G → ℂ) (hφm : Measurable φ) (hφb : ∃ C : ℝ, ∀ g, ‖φ g‖ ≤ C)
    (hφc : HasCompactSupport φ) :
    ∃ T : Lp ℂ 2 μQ →L[ℂ] Lp ℂ 2 μQ,
      (∀ x, T x = heightInverseMultiplication rho m
        (∫ g, φ g • rationalQuotientL2RightAction hG g x ∂Measure.haar)) ∧
      Langlands.Analysis.OperatorIdeals.IsHilbertSchmidt T := by
  have hφ2 : MemLp φ 2 haarA := Langlands.Analysis.memLp_two_of_test haarA φ hφm hφb hφc
  have hφint : Integrable φ haarA := by
    obtain ⟨M, hM⟩ := hφb
    exact memLp_one_iff_integrable.mp
      (hφc.memLp_of_bound hφm.aestronglyMeasurable M (Filter.Eventually.of_forall hM))
  have hRnorm := norm_rationalQuotientL2RightAction (F := F) (G := G) hG
  have hRmeas : ∀ z : Lp ℂ 2 μQ,
      AEStronglyMeasurable (fun g => rationalQuotientL2RightAction hG g z) haarA :=
    fun z => (continuous_rightAction_apply hG z).aestronglyMeasurable
  set Rφ := Langlands.Analysis.integratedIsometricAction haarA
    (rationalQuotientL2RightAction hG) hRnorm hRmeas φ hφint with hRφ
  set T := (heightInverseMultiplication rho m).comp Rφ with hT
  refine ⟨T, fun z => rfl, ?_⟩
  set K := tsupport φ with hK
  have hKc : IsCompact K := hφc
  have hCx : ∀ x : AdelicGroupPoints F G, IsCompact ((x * ·) '' K) := fun x =>
    hKc.image (continuous_const.mul continuous_id)
  have hφx : ∀ x : AdelicGroupPoints F G, MemLp (fun b => φ (x⁻¹ * b)) 2 haarA := fun x =>
    hφ2.comp_measurePreserving (measurePreserving_mul_left haarA x⁻¹)
  have hnx : ∀ x : AdelicGroupPoints F G,
      eLpNorm (fun b => φ (x⁻¹ * b)) 2 haarA = eLpNorm φ 2 haarA := fun x => by
    have h := eLpNorm_comp_measurePreserving (p := 2) hφm.aestronglyMeasurable
      (measurePreserving_mul_left haarA x⁻¹)
    exact h
  let k : Q → Lp ℂ 2 μQ →L[ℂ] ℂ := fun y =>
    heightInverse rho m y •
      (innerSL ℂ ((hφx y.out).star.toLp _)).comp (pullbackOp (hCx y.out))
  have hk_apply : ∀ y z, k y z = heightInverse rho m y *
      inner ℂ ((hφx y.out).star.toLp _) (pullbackOp (hCx y.out) z) := fun y z => rfl
  -- pointwise representation
  have hact : Measurable (fun p : Q × AdelicGroupPoints F G =>
      LeftCosetSpace.rightTranslate Γ p.2 p.1) := by
    have : Continuous (fun p : Q × AdelicGroupPoints F G =>
        LeftCosetSpace.rightTranslate Γ p.2 p.1) :=
      continuous_smul.comp ((MulOpposite.continuous_op.comp continuous_snd).prodMk
        continuous_fst)
    exact this.measurable
  have hrep : ∀ z : Lp ℂ 2 μQ, (T z : Q → ℂ) =ᵐ[μQ] fun y => k y z := by
    intro z
    have hpt := (Langlands.Analysis.integratedTranslationPointwise.{0, 0} Q μQ
      (AdelicGroupPoints F G) haarA (fun y g => LeftCosetSpace.rightTranslate Γ g y) hact
      (fun g => measurePreserving_rightTranslate_of_reductive hG g)
      (rationalQuotientL2RightAction hG) hRnorm hRmeas (fun g f => coeFn_rightAction hG g f)
      φ hφint z).2
    filter_upwards [coeFn_heightInverseMultiplication rho m (Rφ z), hpt] with y h1 h2
    rw [show T z = heightInverseMultiplication rho m (Rφ z) from rfl, h1, h2, hk_apply]
    congr 1
    rw [← Langlands.Analysis.integral_mul_eq_inner haarA _ (hφx y.out)]
    set x := y.out with hx
    calc ∫ g, φ g * z (LeftCosetSpace.rightTranslate Γ g y) ∂haarA
        = ∫ g, φ g * z (LeftCosetSpace.mk Γ (x * g)) ∂haarA := by
          simp only [rightTranslate_eq_mk_out, hx]
      _ = ∫ b, φ (x⁻¹ * b) * z (LeftCosetSpace.mk Γ b) ∂haarA := by
          rw [← integral_mul_left_eq_self (fun b => φ (x⁻¹ * b) * z (LeftCosetSpace.mk Γ b)) x]
          simp only [inv_mul_cancel_left]
      _ = ∫ b, φ (x⁻¹ * b) * ((x * ·) '' K).indicator (fun b => z (LeftCosetSpace.mk Γ b)) b
            ∂haarA := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
          show φ (x⁻¹ * b) * z (LeftCosetSpace.mk Γ b) =
            φ (x⁻¹ * b) * ((x * ·) '' K).indicator (fun b => z (LeftCosetSpace.mk Γ b)) b
          by_cases hb : φ (x⁻¹ * b) = 0
          · rw [hb, zero_mul, zero_mul]
          · have hmem : b ∈ (x * ·) '' K :=
              ⟨x⁻¹ * b, subset_tsupport φ hb, by simp only [mul_inv_cancel_left]⟩
            rw [Set.indicator_of_mem hmem]
      _ = ∫ b, φ (x⁻¹ * b) * (pullbackOp (hCx x) z) b ∂haarA := by
          refine integral_congr_ae ?_
          filter_upwards [coeFn_pullbackOp (hCx x) z] with b hb
          rw [hb]
  -- the dominating function
  set n := (eLpNorm φ 2 haarA).toReal with hn
  let cnt : Q → ℝ≥0∞ := fun y =>
    (({q : AdelicGroupPoints F G | q ∈ Γ ∧ y.out⁻¹ * q * y.out ∈ K * K⁻¹}.encard : ℕ∞) : ℝ≥0∞)
  let gfun : Q → ℝ := fun y =>
    n ^ 2 * (cnt y * ENNReal.ofReal ((rationalLogHeight F G rho y ^ (2 * m))⁻¹)).toReal
  have hbound : ∀ y, ‖k y‖ ^ 2 ≤ gfun y := by
    intro y
    have h1 : ‖k y‖ ≤ (heightPower rho m y)⁻¹ * (n * ((cnt y) ^ (1 / 2 : ℝ)).toReal) := by
      change ‖heightInverse rho m y •
        (innerSL ℂ ((hφx y.out).star.toLp _)).comp (pullbackOp (hCx y.out))‖ ≤ _
      rw [norm_smul]
      have hhi : ‖heightInverse rho m y‖ = (heightPower rho m y)⁻¹ := by
        rw [heightInverse, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (heightPower_pos rho m y))]
      rw [hhi]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (heightPower_pos rho m y).le)
      refine (ContinuousLinearMap.opNorm_comp_le (innerSL ℂ ((hφx y.out).star.toLp _))
        (pullbackOp (hCx y.out))).trans ?_
      rw [innerSL_apply_norm, Lp.norm_toLp, eLpNorm_star, hnx]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [show cnt y = _ from (encard_translate_mul_inv K y.out).symm]
      exact LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _
    have hs : ((cnt y) ^ (1 / 2 : ℝ)).toReal ^ 2 = (cnt y).toReal := by
      rw [← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow, Real.sq_sqrt ENNReal.toReal_nonneg]
    have hσ : 0 ≤ rationalLogHeight F G rho y :=
      zero_le_one.trans (one_le_rationalLogHeight rho y)
    calc ‖k y‖ ^ 2 ≤ ((heightPower rho m y)⁻¹ * (n * ((cnt y) ^ (1 / 2 : ℝ)).toReal)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = gfun y := by
          simp only [gfun]
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hσ _)),
            mul_pow, mul_pow, hs, heightPower, inv_pow, ← pow_mul, mul_comm m 2]
          ring
  have hcnt_meas : Measurable cnt := measurable_conjugationCount (hKc.mul hKc.inv).isClosed
  have hw_meas : Measurable fun y : Q =>
      ENNReal.ofReal ((rationalLogHeight F G rho y ^ (2 * m))⁻¹) :=
    ENNReal.measurable_ofReal.comp ((measurable_rationalLogHeight rho).pow_const _).inv
  have hgint : Integrable gfun μQ := by
    refine Integrable.const_mul ?_ _
    exact integrable_toReal_of_lintegral_ne_top (hcnt_meas.mul hw_meas).aemeasurable
      (hm _ (hKc.mul hKc.inv)).ne
  exact (Langlands.Analysis.OperatorIdeals.hilbertSchmidtDominatedEvaluation.{0, 0, 0}
    (Lp ℂ 2 μQ) Q μQ T k gfun hgint hrep (Filter.Eventually.of_forall hbound)).1

end Langlands.Global
