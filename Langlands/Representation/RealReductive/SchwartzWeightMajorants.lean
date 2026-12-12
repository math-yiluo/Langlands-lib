import Langlands.Representation.RealReductive.CartanCharacterWeightIntegrability
import Langlands.Representation.RealReductive.CartanLengthTranslation
import Langlands.Representation.RealReductive.SphericalXiLogComparison
import Langlands.Representation.RealReductive.ZeroGroupMixedSmoothing
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Smooth compact approximants to the spherical weight -/

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff ENNReal NNReal Topology
open private nu_lt_top_of_compactSupport from
  Langlands.Representation.RealReductive.SliceSchwartzTest

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

local notation "ι" => R.zeroGroupToAlgebra
local notation "σ" => R.cartanLength

private theorem exists_smallSmoothingKernel (d : R.IwasawaCoordinates) :
    ∃ φ : ContDiffBump (1 : A), IsCompact (ι ⁻¹' tsupport (φ : A → ℝ)) ∧
      ∀ g ∈ ι ⁻¹' tsupport (φ : A → ℝ), d.iwasawaLogModulus (g : G) ≤ 1 := by
  have hι : Topology.IsEmbedding ι :=
    Units.isOpenEmbedding_val.isEmbedding.comp R.isClosedEmbedding_zeroGroupToUnits.isEmbedding
  have hsmall : {g : R.zeroGroup | d.iwasawaLogModulus (g : G) ≤ 1} ∈ 𝓝 1 := by
    have ht : Tendsto (fun g : R.zeroGroup => d.iwasawaLogModulus (g : G)) (𝓝 1) (𝓝 0) :=
      d.tendsto_iwasawaLogModulus.comp (continuous_subtype_val.continuousAt (x := 1))
    filter_upwards [ht (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with g hg
    exact le_of_lt hg
  rw [hι.nhds_eq_comap, Filter.mem_comap] at hsmall
  obtain ⟨U, hU, hsmall⟩ := hsmall
  have hu : Set.range (Units.val : Aˣ → A) ∈ 𝓝 (1 : A) :=
    Units.isOpenEmbedding_val.isOpen_range.mem_nhds ⟨1, rfl⟩
  have hU' : U ∈ 𝓝 (1 : A) := by simpa only [map_one] using hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hU' hu)
  let φ : ContDiffBump (1 : A) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hs : tsupport (φ : A → ℝ) ⊆ U ∩ Set.range (Units.val : Aˣ → A) := by
    rw [φ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by dsimp [φ]; linarith)).trans hball
  have hcomp : IsCompact (tsupport (φ : A → ℝ)) := φ.hasCompactSupport
  refine ⟨φ, R.isClosedEmbedding_zeroGroupToUnits.isCompact_preimage
    (Units.isOpenEmbedding_val.isInducing.isCompact_preimage' hcomp (fun _ hx => (hs hx).2)),
    fun g hg => ?_⟩
  exact hsmall (show ι g ∈ U from (hs hg).1)

private theorem compact_cartanLength_translate (K : Set R.zeroGroup) (hK : IsCompact K) :
    ∃ D : ℝ, 0 < D ∧ ∀ g : R.zeroGroup, ∀ y ∈ K, ∀ z ∈ K,
      (1 + σ (↑(y⁻¹ * g * z) : G) ≤ D * (1 + σ (g : G))) ∧
      (1 + σ (g : G) ≤ D * (1 + σ (↑(y⁻¹ * g * z) : G))) := by
  obtain ⟨B, hB, hmul⟩ := R.exists_cartanLength_mul_le
  let L (y : R.zeroGroup) : ℝ := max (σ (y : G)) (σ (↑y⁻¹ : G))
  have hL : Continuous L := (R.continuous_cartanLength_of_traceForm.comp continuous_subtype_val).max
    (R.continuous_cartanLength_of_traceForm.comp (continuous_subtype_val.comp continuous_inv))
  obtain ⟨b, hb⟩ := hK.bddAbove_image hL.continuousOn
  let M := max 0 b
  have hM : 0 ≤ M := le_max_left _ _
  have hbounds (x : R.zeroGroup) (hx : x ∈ K) : σ (x : G) ≤ M ∧ σ (↑x⁻¹ : G) ≤ M := by
    have hxM : L x ≤ M := (hb ⟨x, hx, rfl⟩).trans (le_max_right _ _)
    exact ⟨(le_max_left _ _).trans hxM, (le_max_right _ _).trans hxM⟩
  let D := max (1 + B * (B * M + M)) (B * B)
  have hD : 0 < D := (mul_pos hB hB).trans_le (le_max_right _ _)
  have hcomp (a g b : G) (ha : σ a ≤ M) (hb : σ b ≤ M) :
      1 + σ (a * g * b) ≤ D * (1 + σ g) := by
    have hl := (hmul a g).trans (mul_le_mul_of_nonneg_left (add_le_add ha le_rfl) hB.le)
    calc
      1 + σ (a * g * b) ≤ 1 + B * (σ (a * g) + σ b) := add_le_add le_rfl (hmul _ _)
      _ ≤ 1 + B * (B * (M + σ g) + M) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hl hb) hB.le)
      _ = (1 + B * (B * M + M)) + (B * B) * σ g := by ring
      _ ≤ D + D * σ g := add_le_add (le_max_left _ _)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (R.cartanLength_nonneg _))
      _ = D * (1 + σ g) := by ring
  refine ⟨D, hD, fun g y hy z hz => ⟨?_, ?_⟩⟩
  · exact hcomp (↑y⁻¹ : G) (g : G) z (hbounds y hy).2 (hbounds z hz).1
  · have h := hcomp (y : G) (↑(y⁻¹ * g * z) : G) (↑z⁻¹ : G)
      (hbounds y hy).1 (hbounds z hz).2
    have heq : y * (y⁻¹ * g * z) * z⁻¹ = g := by group
    change 1 + σ (↑(y * (y⁻¹ * g * z) * z⁻¹) : G) ≤ _ at h
    simpa only [heq] using h

private def realSphericalWeight (d : R.IwasawaCoordinates) (r : ℝ) (g : R.zeroGroup) : ℝ :=
  sphericalXi d (g : G) * (1 + σ (g : G)) ^ (-r)

private theorem realSphericalWeight_pos (d : R.IwasawaCoordinates) (r : ℝ) (g : R.zeroGroup) :
    0 < realSphericalWeight d r g :=
  mul_pos (sphericalXi_pos d _) (Real.rpow_pos_of_pos
    (by linarith [R.cartanLength_nonneg (g : G)]) _)

private theorem compact_sphericalWeight_translate (hI : R.IsInnerType) (d : R.IwasawaCoordinates)
    (K : Set R.zeroGroup) (hK : IsCompact K) (hLog : ∀ g ∈ K, d.iwasawaLogModulus (g : G) ≤ 1)
    (r : ℝ) (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : R.zeroGroup, ∀ y ∈ K, ∀ z ∈ K,
      (realSphericalWeight d r (y⁻¹ * g * z) ≤ C * realSphericalWeight d r g) ∧
      (realSphericalWeight d r g ≤ C * realSphericalWeight d r (y⁻¹ * g * z)) ∧
      (1 + σ (↑(y⁻¹ * g * z) : G) ≤ C * (1 + σ (g : G))) := by
  obtain ⟨D, hD, hDlen⟩ := compact_cartanLength_translate K hK
  let C := max D (Real.exp 2 * D ^ r)
  have hC : 0 < C := hD.trans_le (le_max_left _ _)
  have hbound (a b : R.zeroGroup)
      (hx : Real.log (sphericalXi d (a : G)) - Real.log (sphericalXi d (b : G)) ≤ 2)
      (hℓ : 1 + σ (b : G) ≤ D * (1 + σ (a : G))) :
      realSphericalWeight d r a ≤ C * realSphericalWeight d r b := by
    have ha : 0 < 1 + σ (a : G) := by linarith [R.cartanLength_nonneg (a : G)]
    have hb : 0 < 1 + σ (b : G) := by linarith [R.cartanLength_nonneg (b : G)]
    have hXi : sphericalXi d (a : G) ≤ Real.exp 2 * sphericalXi d (b : G) := by
      rw [← Real.exp_log (sphericalXi_pos d (a : G)), ← Real.exp_log (sphericalXi_pos d (b : G)),
        ← Real.exp_add, Real.exp_le_exp]
      linarith
    have hp := Real.rpow_le_rpow hb.le hℓ hr
    rw [Real.mul_rpow hD.le ha.le] at hp
    have hinv : (1 + σ (a : G)) ^ (-r) ≤ D ^ r * (1 + σ (b : G)) ^ (-r) := by
      rw [Real.rpow_neg ha.le, Real.rpow_neg hb.le, ← div_eq_mul_inv]
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hb r)).2
      rw [inv_mul_eq_div]
      exact (div_le_iff₀ (Real.rpow_pos_of_pos ha r)).2 (by
        simpa only [mul_comm] using hp)
    calc
      realSphericalWeight d r a ≤ (Real.exp 2 * sphericalXi d (b : G)) *
          (D ^ r * (1 + σ (b : G)) ^ (-r)) :=
        mul_le_mul hXi hinv (Real.rpow_nonneg ha.le _)
          (mul_nonneg (Real.exp_nonneg _) (sphericalXi_pos d _).le)
      _ = (Real.exp 2 * D ^ r) * realSphericalWeight d r b := by unfold realSphericalWeight; ring
      _ ≤ C * realSphericalWeight d r b :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (realSphericalWeight_pos d r b).le
  refine ⟨C, hC, fun g y hy z hz => ?_⟩
  have hl := (d.abs_log_sphericalXi_mul_left_sub_le hI ((y : G)⁻¹) (g : G)).trans
    (by simpa only [inv_inv] using hLog y hy)
  have hr' := (d.abs_log_sphericalXi_mul_sub_le ((y : G)⁻¹ * (g : G)) (z : G)).trans (hLog z hz)
  obtain ⟨hℓ₁, hℓ₂⟩ := hDlen g y hy z hz
  rcases abs_le.mp hl with ⟨hl₁, hl₂⟩
  rcases abs_le.mp hr' with ⟨hr₁, hr₂⟩
  refine ⟨hbound (y⁻¹ * g * z) g ?_ hℓ₂, hbound g (y⁻¹ * g * z) ?_ hℓ₁,
    hℓ₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [R.cartanLength_nonneg (g : G)]))⟩
  all_goals
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    linarith

section IntegralBounds

variable (μ : Measure R.zeroGroup) [IsFiniteMeasureOnCompacts μ]
  {φ ψ : A → ℝ} {K : Set R.zeroGroup} (hK : IsCompact K)
  (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
  (hφK : ∀ y : R.zeroGroup, y ∉ K → φ (R.zeroGroupToAlgebra y) = 0)
  (hψK : ∀ z : R.zeroGroup, z ∉ K → ψ (R.zeroGroupToAlgebra z) = 0)
  {f : R.zeroGroup → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)

include hK hψ hψK hf in
private theorem integrable_rightKernel_product (x : R.zeroGroup) :
    Integrable (fun z => ψ (ι z) * f (x * z)) μ :=
  ((hψ.continuous.comp R.continuous_zeroGroupToAlgebra).mul (hf.comp (continuous_const.mul
    continuous_id))).integrable_of_hasCompactSupport
      ((HasCompactSupport.intro hK hψK).mul_right (f' := fun z => f (x * z)))

include hK hφ hφK hψ hf hfc in
private theorem integrable_leftKernel_product (g : R.zeroGroup) :
    Integrable (fun y => φ (ι y) * R.rightKernelSmoothing μ ψ f (y⁻¹ * g)) μ := by
  have hJ : Continuous (fun y => R.rightKernelSmoothing μ ψ f (y⁻¹ * g)) :=
    (R.continuous_rightKernelSmoothing μ hψ hf hfc).comp (continuous_inv.mul continuous_const)
  have hc : HasCompactSupport (φ ∘ ι) := HasCompactSupport.intro hK hφK
  exact ((hφ.continuous.comp R.continuous_zeroGroupToAlgebra).mul hJ).integrable_of_hasCompactSupport
    (hc.mul_right (f' := fun y => R.rightKernelSmoothing μ ψ f (y⁻¹ * g)))

variable [μ.IsMulRightInvariant] [μ.IsInvInvariant]

include hK hφ hφK hψ hψK hf hfc in
private theorem norm_twoSidedKernelSmoothing_le (g : R.zeroGroup) (b : ℝ)
    (hbound : ∀ y ∈ K, ∀ z ∈ K, ‖f (y⁻¹ * g * z)‖ ≤ b) :
    ‖R.twoSidedKernelSmoothing μ φ ψ f g‖ ≤
      (∫ y, ‖φ (ι y)‖ ∂μ) * ((∫ z, ‖ψ (ι z)‖ ∂μ) * b) := by
  let J := R.rightKernelSmoothing μ ψ f
  have hψi := (hψ.continuous.comp R.continuous_zeroGroupToAlgebra).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hK hψK) (μ := μ)
  have hφi := (hφ.continuous.comp R.continuous_zeroGroupToAlgebra).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hK hφK) (μ := μ)
  have hJ (y : R.zeroGroup) (hy : y ∈ K) :
      ‖J (y⁻¹ * g)‖ ≤ (∫ z, ‖ψ (ι z)‖ ∂μ) * b := by
    dsimp only [J]
    rw [R.rightKernelSmoothing_eq_integral, ← integral_mul_const]
    refine (norm_integral_le_integral_norm _).trans (integral_mono
      (integrable_rightKernel_product μ hK hψ hψK hf _).norm (hψi.norm.mul_const b) fun z => ?_)
    rw [norm_mul]
    by_cases hz : z ∈ K
    · exact mul_le_mul_of_nonneg_left (hbound y hy z hz) (norm_nonneg _)
    · simp [hψK z hz]
  rw [twoSidedKernelSmoothing, R.leftKernelSmoothing_eq_integral, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (integrable_leftKernel_product μ hK hφ hψ hφK hf hfc g).norm
    (hφi.norm.mul_const _) fun y => ?_)
  rw [norm_mul]
  by_cases hy : y ∈ K
  · exact mul_le_mul_of_nonneg_left (hJ y hy) (norm_nonneg _)
  · simp [hφK y hy]

include hK hφ hφK hψ hψK hf hfc in
private theorem le_twoSidedKernelSmoothing (g : R.zeroGroup) (b : ℝ)
    (hφ₀ : ∀ y, 0 ≤ φ (ι y)) (hψ₀ : ∀ z, 0 ≤ ψ (ι z))
    (hbound : ∀ y ∈ K, ∀ z ∈ K, b ≤ f (y⁻¹ * g * z)) :
    (∫ y, φ (ι y) ∂μ) * ((∫ z, ψ (ι z) ∂μ) * b) ≤ R.twoSidedKernelSmoothing μ φ ψ f g := by
  have hψi := (hψ.continuous.comp R.continuous_zeroGroupToAlgebra).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hK hψK) (μ := μ)
  have hφi := (hφ.continuous.comp R.continuous_zeroGroupToAlgebra).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hK hφK) (μ := μ)
  have hJ (y : R.zeroGroup) (hy : y ∈ K) :
      (∫ z, ψ (ι z) ∂μ) * b ≤ R.rightKernelSmoothing μ ψ f (y⁻¹ * g) := by
    rw [R.rightKernelSmoothing_eq_integral, ← integral_mul_const]
    refine integral_mono (hψi.mul_const b) (integrable_rightKernel_product μ hK hψ hψK hf _) fun z => ?_
    by_cases hz : z ∈ K
    · exact mul_le_mul_of_nonneg_left (hbound y hy z hz) (hψ₀ z)
    · simp [hψK z hz]
  rw [twoSidedKernelSmoothing, R.leftKernelSmoothing_eq_integral, ← integral_mul_const]
  refine integral_mono (hφi.mul_const _)
    (integrable_leftKernel_product μ hK hφ hψ hφK hf hfc g) fun y => ?_
  by_cases hy : y ∈ K
  · exact mul_le_mul_of_nonneg_left (hJ y hy) (hφ₀ y)
  · simp [hφK y hy]

include hK hφ hφK hψ hψK hf hfc in
private theorem twoSidedKernelSmoothing_mono (hφ₀ : ∀ y, 0 ≤ φ (ι y)) (hψ₀ : ∀ z, 0 ≤ ψ (ι z))
    {f' : R.zeroGroup → ℝ} (hf' : Continuous f') (hfc' : HasCompactSupport f')
    (h : f ≤ f') (g : R.zeroGroup) :
    R.twoSidedKernelSmoothing μ φ ψ f g ≤ R.twoSidedKernelSmoothing μ φ ψ f' g := by
  simp only [twoSidedKernelSmoothing, R.leftKernelSmoothing_eq_integral]
  refine integral_mono (integrable_leftKernel_product μ hK hφ hψ hφK hf hfc g)
    (integrable_leftKernel_product μ hK hφ hψ hφK hf' hfc' g) fun y => ?_
  apply mul_le_mul_of_nonneg_left _ (hφ₀ y)
  simp only [R.rightKernelSmoothing_eq_integral]
  exact integral_mono (integrable_rightKernel_product μ hK hψ hψK hf _)
    (integrable_rightKernel_product μ hK hψ hψK hf' _) fun z =>
      mul_le_mul_of_nonneg_left (h (y⁻¹ * g * z)) (hψ₀ z)

end IntegralBounds

/-- For a finite list of Schwartz seminorms, sufficiently rapid polynomial
decay of the spherical weight permits compactly supported smooth majorants.
Their increasing pointwise supremum dominates the weight. -/
theorem exists_sphericalXiWeight_majorants (hI : R.IsInnerType) (d : R.IwasawaCoordinates)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    {n : ℕ} (left right : Fin n → List R.zeroGroupLieAlgebra) (s : Fin n → ℝ) :
    ∃ (r : ℝ) (f : ℕ → R.zeroGroup → ℝ) (B : Fin n → ℝ≥0),
      0 ≤ r ∧ Monotone f ∧ (∀ j g, 0 ≤ f j g) ∧
      (∀ g, ‖R.sphericalXiWeight d r g‖ₑ ≤ ⨆ j, ENNReal.ofReal (f j g)) ∧
      (∀ j, Continuous (f j) ∧ HasCompactSupport (f j) ∧ R.schwartzSpace d (fun g => (f j g : ℂ))) ∧
      ∀ j i, schwartzDerivativeSeminorm d (left i) (right i) (s i) (fun g => (f j g : ℂ)) ≤ B i := by
  let : μ.IsMulRightInvariant := R.isMulRightInvariant_zeroGroup_haar hI μ
  let : μ.IsInvInvariant := R.isInvInvariant_zeroGroup_haar hI μ
  let : T2Space R.zeroGroup := R.isClosedEmbedding_zeroGroupToUnits.t2Space
  let r : ℝ := ∑ i, max 0 (s i)
  have hr : 0 ≤ r := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hs (i : Fin n) : s i ≤ r := (le_max_right _ _).trans
    (Finset.single_le_sum (f := fun i => max 0 (s i)) (fun _ _ => le_max_left _ _) (Finset.mem_univ _))
  let W := realSphericalWeight d r
  have hW : Continuous W := Complex.continuous_re.comp (R.continuous_sphericalXiWeight d r)
  have hW₀ (g : R.zeroGroup) : 0 ≤ W g := (realSphericalWeight_pos d r g).le
  obtain ⟨φ, hK, hLog⟩ := exists_smallSmoothingKernel d
  let K := ι ⁻¹' tsupport (φ : A → ℝ)
  have hp : HasCompactSupport ((φ : A → ℝ) ∘ ι) :=
    R.hasCompactSupport_iteratedLeftKernelDerivative φ [] hK
  have hpK (y : R.zeroGroup) (hy : y ∉ K) : φ (ι y) = 0 := image_eq_zero_of_notMem_tsupport hy
  have hp₀ (y : R.zeroGroup) : 0 ≤ φ (ι y) := φ.nonneg
  have hpi := (φ.continuous.comp R.continuous_zeroGroupToAlgebra).integrable_of_hasCompactSupport hp
    (μ := μ)
  let m := ∫ y, φ (ι y) ∂μ
  have hm : 0 < m := integral_pos_of_integrable_nonneg_nonzero
    (φ.continuous.comp R.continuous_zeroGroupToAlgebra) hpi hp₀
    (x := 1) (by
      rw [map_one, φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)]
      exact one_ne_zero)
  obtain ⟨C, hC, hcomp⟩ := compact_sphericalWeight_translate hI d K hK hLog r hr
  let a := C / (m * m)
  have ha : 0 < a := div_pos hC (mul_pos hm hm)
  let χ (j : ℕ) (g : R.zeroGroup) : ℝ := min 1 (max 0 ((j : ℝ) + 1 - σ (g : G)))
  let u (j : ℕ) (g : R.zeroGroup) : ℝ := (a * χ j g) * W g
  have hχ₀ (j : ℕ) (g : R.zeroGroup) : 0 ≤ χ j g := le_min zero_le_one (le_max_left _ _)
  have hχ₁ (j : ℕ) (g : R.zeroGroup) : χ j g ≤ 1 := min_le_left _ _
  have hu₀ (j : ℕ) (g : R.zeroGroup) : 0 ≤ u j g := mul_nonneg (mul_nonneg ha.le (hχ₀ j g)) (hW₀ g)
  have hu (j : ℕ) : Continuous (u j) :=
    (continuous_const.mul (continuous_const.min (continuous_const.max
      (continuous_const.sub (R.continuous_cartanLength_of_traceForm.comp continuous_subtype_val))))).mul hW
  have huc (j : ℕ) : HasCompactSupport (u j) := by
    have hc := R.isClosed_zeroGroup.isClosedEmbedding_subtypeVal.isCompact_preimage
      (R.isCompact_cartanLength_sublevel ((j : ℝ) + 1))
    refine HasCompactSupport.intro hc fun g hg => ?_
    have hσ : (j : ℝ) + 1 < σ (g : G) := lt_of_not_ge hg
    simp only [u, χ, max_eq_left (sub_nonpos.mpr hσ.le), min_eq_right zero_le_one, mul_zero, zero_mul]
  let f (j : ℕ) := R.twoSidedKernelSmoothing μ φ φ (u j)
  have hfc (j : ℕ) : HasCompactSupport (f j) := R.hasCompactSupport_twoSidedKernelSmoothing μ hp hp (huc j)
  let lp (word : List R.zeroGroupLieAlgebra) :=
    iteratedLeftKernelDerivative (word.map fun X => -(X : A)) φ
  let rp (word : List R.zeroGroupLieAlgebra) :=
    iteratedLeftKernelDerivative (word.map fun X => (X : A)) φ
  let B (i : Fin n) : ℝ≥0 :=
    ⟨(∫ y, ‖rp (right i) (ι y)‖ ∂μ) * ((∫ z, ‖lp (left i) (ι z)‖ ∂μ) * (a * C)),
      mul_nonneg (integral_nonneg fun _ => norm_nonneg _)
        (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (mul_nonneg ha.le hC.le))⟩
  have hfcont (j : ℕ) : Continuous (f j) :=
    R.continuous_twoSidedKernelSmoothing μ φ.contDiff φ.contDiff hp (hu j) (huc j)
  have hderiv (j : ℕ) (l w : List R.zeroGroupLieAlgebra) :
      R.mixedInvariantDerivative l w (fun g => (f j g : ℂ)) =
        fun g => (R.twoSidedKernelSmoothing μ (rp w) (lp l) (u j) g : ℂ) :=
    R.mixedInvariantDerivative_twoSidedKernelSmoothing μ hI l w φ.contDiff φ.contDiff hK hK (hu j) (huc j)
  refine ⟨r, f, B, hr, ?_, ?_, ?_, fun j => ⟨hfcont j, hfc j, ?_⟩, ?_⟩
  · intro j k hjk g
    apply twoSidedKernelSmoothing_mono μ hK φ.contDiff φ.contDiff hpK hpK (hu j) (huc j)
      hp₀ hp₀ (hu k) (huc k) _ g
    intro x
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ ha.le) (hW₀ x)
    exact min_le_min_left _ (max_le_max_left _ (sub_le_sub_right (by exact_mod_cast Nat.add_le_add_right hjk 1) _))
  · intro j g
    dsimp only [f]
    rw [R.twoSidedKernelSmoothing_eq_integral]
    exact integral_nonneg fun y => mul_nonneg (hp₀ y)
      (integral_nonneg fun z => mul_nonneg (hp₀ z) (hu₀ j _))
  · intro g
    obtain ⟨j, hj⟩ := exists_nat_ge (C * (1 + σ (g : G)))
    have hlow (y : R.zeroGroup) (hy : y ∈ K) (z : R.zeroGroup) (hz : z ∈ K) :
        a * (W g / C) ≤ u j (y⁻¹ * g * z) := by
      obtain ⟨_, hw, hl⟩ := hcomp g y hy z hz
      have hχ : χ j (y⁻¹ * g * z) = 1 := by
        apply min_eq_left
        exact (show 1 ≤ (j : ℝ) + 1 - σ (↑(y⁻¹ * g * z) : G) by linarith).trans (le_max_right _ _)
      dsimp only [u]
      rw [hχ, mul_one]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hC).2 (by simpa only [mul_comm] using hw)) ha.le
    have hlow' := le_twoSidedKernelSmoothing μ hK φ.contDiff φ.contDiff hpK hpK (hu j) (huc j)
      g _ hp₀ hp₀ hlow
    change m * (m * (a * (W g / C))) ≤ f j g at hlow'
    have heq : m * (m * (a * (W g / C))) = W g := by
      dsimp only [a]
      field_simp [hm.ne', hC.ne']
    rw [heq] at hlow'
    have hWnorm : ‖R.sphericalXiWeight d r g‖ = W g := by
      change ‖(W g : ℂ)‖ = W g
      rw [Complex.norm_real, Real.norm_of_nonneg (hW₀ _)]
    rw [← ofReal_norm, hWnorm]
    exact le_iSup_of_le j (ENNReal.ofReal_le_ofReal hlow')
  · refine ⟨R.isSmoothOnZeroGroup_twoSidedKernelSmoothing μ hI φ.contDiff φ.contDiff hp (hu j) (huc j),
      fun l w t ht => ?_⟩
    rw [schwartzDerivativeSeminorm, hderiv j l w]
    exact nu_lt_top_of_compactSupport
      (Complex.continuous_ofReal.comp (R.continuous_twoSidedKernelSmoothing μ
        (contDiff_iteratedLeftKernelDerivative φ.contDiff _) (contDiff_iteratedLeftKernelDerivative φ.contDiff _)
        (R.hasCompactSupport_iteratedLeftKernelDerivative φ _ hK) (hu j) (huc j)))
      ((R.hasCompactSupport_twoSidedKernelSmoothing μ
        (R.hasCompactSupport_iteratedLeftKernelDerivative φ _ hK)
        (R.hasCompactSupport_iteratedLeftKernelDerivative φ _ hK) (huc j)).comp_left
        Complex.ofReal_zero) d ht
  · intro j i
    rw [schwartzDerivativeSeminorm, hderiv j (left i) (right i)]
    unfold HarishChandraSchwartz.nu
    refine iSup_le fun g => ?_
    have hfo (y : R.zeroGroup) (hy : y ∈ K) (z : R.zeroGroup) (hz : z ∈ K) :
        ‖u j (y⁻¹ * g * z)‖ ≤ a * C * W g := by
      rw [Real.norm_of_nonneg (hu₀ j _)]
      dsimp only [u]
      rw [mul_assoc]
      calc
        a * (χ j (y⁻¹ * g * z) * W (y⁻¹ * g * z)) ≤ a * (1 * W (y⁻¹ * g * z)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hχ₁ _ _) (hW₀ _)) ha.le
        _ ≤ a * (C * W g) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left (hcomp g y hy z hz).1 ha.le
        _ = a * C * W g := (mul_assoc _ _ _).symm
    have hbound := norm_twoSidedKernelSmoothing_le μ hK
      (contDiff_iteratedLeftKernelDerivative φ.contDiff (List.map (fun X => (X : A)) (right i)))
      (contDiff_iteratedLeftKernelDerivative φ.contDiff (List.map (fun X => -(X : A)) (left i)))
      (fun y hy => image_eq_zero_of_notMem_tsupport (fun h => hy
        (tsupport_iteratedLeftKernelDerivative_subset _ _ h)))
      (fun z hz => image_eq_zero_of_notMem_tsupport (fun h => hz
        (tsupport_iteratedLeftKernelDerivative_subset _ _ h))) (hu j) (huc j) g _ hfo
    have hbound' : ‖R.twoSidedKernelSmoothing μ (rp (right i)) (lp (left i)) (u j) g‖ ≤
        (B i : ℝ) * W g := by
      change _ ≤ ((∫ y, ‖rp (right i) (ι y)‖ ∂μ) *
        ((∫ z, ‖lp (left i) (ι z)‖ ∂μ) * (a * C))) * W g
      simpa only [mul_assoc] using hbound
    let ξ := sphericalXi d (g : G)
    let L := 1 + σ (g : G)
    have hξ : 0 < ξ := sphericalXi_pos d _
    have hL : 1 ≤ L := by dsimp [L]; linarith [R.cartanLength_nonneg (g : G)]
    have hL' : 0 < L := zero_lt_one.trans_le hL
    have hwt : W g * (ξ⁻¹ * L ^ (s i)) ≤ 1 := by
      calc
        W g * (ξ⁻¹ * L ^ (s i)) ≤ W g * (ξ⁻¹ * L ^ r) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hL (hs i)) (inv_nonneg.mpr hξ.le)) (hW₀ _)
        _ = 1 := by
          change ξ * L ^ (-r) * (ξ⁻¹ * L ^ r) = 1
          rw [Real.rpow_neg hL'.le]
          field_simp [hξ.ne', (Real.rpow_pos_of_pos hL' r).ne']
    rw [← ofReal_norm, Complex.norm_real, HarishChandraSchwartz.weight,
      ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    change _ * (ξ⁻¹ * L ^ (s i)) ≤ (B i : ℝ)
    calc
      _ ≤ ((B i : ℝ) * W g) * (ξ⁻¹ * L ^ (s i)) :=
        mul_le_mul_of_nonneg_right hbound' (mul_nonneg (inv_nonneg.mpr hξ.le) (Real.rpow_nonneg hL'.le _))
      _ = (B i : ℝ) * (W g * (ξ⁻¹ * L ^ (s i))) := mul_assoc _ _ _
      _ ≤ (B i : ℝ) := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hwt (B i).coe_nonneg

end Langlands.RealReductive.RealReductiveGroup
