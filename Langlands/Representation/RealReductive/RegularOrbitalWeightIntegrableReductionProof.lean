import Langlands.Representation.RealReductive.CartanLengthProduct
import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientBound
import Langlands.Representation.RealReductive.RegularOrbitalWeightIntegrableReductionStatement
import Langlands.Representation.RealReductive.SphericalXiLogComparison
import Langlands.Representation.RealReductive.ZeroGroupMixedSmoothing
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.UrysohnsLemma

/-! # Integrability of the orbital weight from temperedness -/

noncomputable section

set_option autoImplicit false

open Filter Function Langlands.LinearLieGroup MeasureTheory Set Topology
open Langlands.TraceFormula (twistedOrbitFunction)
open scoped ContDiff ENNReal NNReal Langlands.RealReductive

namespace Langlands.RealReductive

open private nu_lt_top_of_compactSupport from
  Langlands.Representation.RealReductive.SliceSchwartzTest

universe u v

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

local notation "H" => R.zeroGroup
local notation "ι" => R.zeroGroupToAlgebra

private def orbitalWeight (d : R.IwasawaCoordinates) (r : ℝ) (g : H) : ℝ :=
  RealReductiveGroup.sphericalXi d (g : G) * (1 + R.cartanLength (g : G)) ^ (-r)

private theorem orbitalWeight_pos (d : R.IwasawaCoordinates) (r : ℝ) (g : H) :
    0 < orbitalWeight R d r g := by
  have hσ := R.cartanLength_nonneg (g : G)
  exact mul_pos (RealReductiveGroup.sphericalXi_pos d _) (Real.rpow_pos_of_pos (by linarith) _)

private theorem continuous_orbitalWeight (d : R.IwasawaCoordinates) (r : ℝ) :
    Continuous (orbitalWeight R d r) := by
  refine ((RealReductiveGroup.continuous_sphericalXi d).comp continuous_subtype_val).mul
    ((continuous_const.add
      (R.continuous_cartanLength_of_traceForm.comp continuous_subtype_val)).rpow_const fun g => ?_)
  apply Or.inl
  change 1 + R.cartanLength (g : G) ≠ 0
  exact ne_of_gt (by linarith [R.cartanLength_nonneg (g : G)])

private theorem exists_orbitalWeight_comparison (hI : R.IsInnerType) (d : R.IwasawaCoordinates)
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ (U : Set H) (B : ℝ), U ∈ 𝓝 (1 : H) ∧ 0 < B ∧
      ∀ y ∈ U, ∀ z ∈ U, ∀ g : H,
        orbitalWeight R d r (y⁻¹ * g * z) ≤ B * orbitalWeight R d r g ∧
        orbitalWeight R d r g ≤ B * orbitalWeight R d r (y⁻¹ * g * z) := by
  let σ (g : H) := R.cartanLength (g : G)
  let Ξ (g : H) := RealReductiveGroup.sphericalXi d (g : G)
  have hσ₀ (g : H) : 0 ≤ σ g := R.cartanLength_nonneg _
  have hσ₁ : σ 1 = 0 := by
    change R.cartanLength 1 = 0
    calc
      _ = R.cartanLength (R.cartanMap (1, 0)) := by simp [R.cartanMap_apply]
      _ = 0 := by rw [R.cartanLength_cartanMap]; simp
  have hσ : Tendsto σ (𝓝 (1 : H)) (𝓝 0) := by
    rw [← hσ₁]
    exact (R.continuous_cartanLength_of_traceForm.comp continuous_subtype_val).tendsto _
  have hInv : Tendsto (fun x : H => x⁻¹) (𝓝 1) (𝓝 1) := by
    simpa only [inv_one] using (continuous_inv.tendsto (1 : H))
  have hCoe : Tendsto (fun x : H => (x : G)) (𝓝 1) (𝓝 1) := by
    simpa only [Subgroup.coe_one] using (continuous_subtype_val.tendsto (1 : H))
  have hδ := d.tendsto_iwasawaLogModulus.comp hCoe
  let U := {x : H | σ x ≤ 1 ∧ σ x⁻¹ ≤ 1 ∧ d.iwasawaLogModulus (x : G) ≤ 1}
  have hU : U ∈ 𝓝 (1 : H) :=
    (hσ.eventually (Iic_mem_nhds zero_lt_one)).and
      (((hσ.comp hInv).eventually (Iic_mem_nhds zero_lt_one)).and
        (hδ.eventually (Iic_mem_nhds zero_lt_one)))
  obtain ⟨L, hL, hmul⟩ := R.exists_cartanLength_mul_le
  have hL₀ : 0 ≤ L := hL.le
  let M := 1 + L + L * L
  have hM : 0 < M := by positivity
  have htranslate (y g z : H) (hy : σ y ≤ 1) (hz : σ z ≤ 1) :
      1 + σ (y * g * z) ≤ M * (1 + σ g) := by
    have hyg : σ (y * g) ≤ L * (1 + σ g) :=
      (hmul (y : G) (g : G)).trans
        (mul_le_mul_of_nonneg_left (add_le_add hy (le_refl (σ g))) hL₀)
    calc
      _ ≤ 1 + L * (σ (y * g) + σ z) :=
        add_le_add (le_refl 1) (hmul ((y : G) * (g : G)) (z : G))
      _ ≤ 1 + L * (L * (1 + σ g) + 1) :=
        add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left (add_le_add hyg hz) hL₀)
      _ ≤ _ := by
        dsimp only [M]
        nlinarith only [mul_nonneg (add_nonneg zero_le_one hL₀) (hσ₀ g)]
  let B := Real.exp 2 * M ^ r
  have hB : 0 < B := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hM _)
  have hcompare (a b : H) (hlog : Real.log (Ξ a) - Real.log (Ξ b) ≤ 2)
      (hlen : 1 + σ b ≤ M * (1 + σ a)) :
      orbitalWeight R d r a ≤ B * orbitalWeight R d r b := by
    have ha : 0 < 1 + σ a := by linarith [hσ₀ a]
    have hb : 0 < 1 + σ b := by linarith [hσ₀ b]
    have hΞa := RealReductiveGroup.sphericalXi_pos d (a : G)
    have hΞb := RealReductiveGroup.sphericalXi_pos d (b : G)
    have hΞ : Ξ a ≤ Real.exp 2 * Ξ b := by
      have h := Real.exp_le_exp.mpr (show Real.log (Ξ a) ≤ 2 + Real.log (Ξ b) by linarith)
      rw [Real.exp_add, Real.exp_log hΞa, Real.exp_log hΞb] at h
      exact h
    have hpow := Real.rpow_le_rpow hb.le hlen hr
    rw [Real.mul_rpow hM.le ha.le] at hpow
    change Ξ a * (1 + σ a) ^ (-r) ≤ B * (Ξ b * (1 + σ b) ^ (-r))
    rw [Real.rpow_neg ha.le, Real.rpow_neg hb.le, ← div_eq_mul_inv, ← div_eq_mul_inv, ← mul_div_assoc]
    apply (div_le_div_iff₀ (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _)).2
    calc
      _ ≤ (Real.exp 2 * Ξ b) * (M ^ r * (1 + σ a) ^ r) :=
        mul_le_mul hΞ hpow (Real.rpow_nonneg hb.le _) (mul_nonneg (Real.exp_nonneg _) hΞb.le)
      _ = _ := by dsimp only [B]; ring
  refine ⟨U, B, hU, hB, fun y hy z hz g => ?_⟩
  have hleft := d.abs_log_sphericalXi_mul_left_sub_le hI (y : G)⁻¹ (g : G)
  have hright := d.abs_log_sphericalXi_mul_sub_le ((y : G)⁻¹ * (g : G)) (z : G)
  have hl : |Real.log (Ξ (y⁻¹ * g)) - Real.log (Ξ g)| ≤ 1 := by
    rw [inv_inv] at hleft
    exact hleft.trans hy.2.2
  have hh : |Real.log (Ξ (y⁻¹ * g * z)) - Real.log (Ξ (y⁻¹ * g))| ≤ 1 :=
    hright.trans hz.2.2
  have hfwd := htranslate y⁻¹ g z hy.2.1 hz.1
  have hrev := htranslate y (y⁻¹ * g * z) z⁻¹ hy.1 hz.2.1
  rw [show y * (y⁻¹ * g * z) * z⁻¹ = g by group] at hrev
  exact ⟨hcompare _ _ (by linarith [(abs_le.mp hl).2, (abs_le.mp hh).2]) hrev,
    hcompare _ _ (by linarith [(abs_le.mp hl).1, (abs_le.mp hh).1]) hfwd⟩

private theorem exists_orbital_smoothing_kernel (μ : Measure H) [μ.IsHaarMeasure]
    {U : Set H} (hU : U ∈ 𝓝 (1 : H)) :
    ∃ φ : A → ℝ, ContDiff ℝ ∞ φ ∧ (∀ a, 0 ≤ φ a) ∧
      IsCompact (ι ⁻¹' tsupport φ) ∧ ι ⁻¹' tsupport φ ⊆ U ∧ 0 < ∫ y, φ (ι y) ∂μ := by
  let := R.t2Space
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  obtain ⟨K, hK₁, hKU, hK⟩ := LocallyCompactSpace.local_compact_nhds (1 : H) U hU
  have hEmb : IsEmbedding ι :=
    Units.isOpenEmbedding_val.isEmbedding.comp (R.isEmbedding.comp IsEmbedding.subtypeVal)
  rw [hEmb.nhds_eq_comap, map_one, Filter.mem_comap] at hK₁
  obtain ⟨V, hV, hVK⟩ := hK₁
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.mp hV
  let φ : ContDiffBump (1 : A) :=
    ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hφ : ContDiff ℝ ∞ (φ : A → ℝ) := φ.contDiff
  have hφK : ι ⁻¹' tsupport (φ : A → ℝ) ⊆ K := by
    rw [φ.tsupport_eq]
    exact (preimage_mono ((Metric.closedBall_subset_ball (by dsimp only [φ]; linarith)).trans
      hεV)).trans hVK
  have hφc : IsCompact (ι ⁻¹' tsupport (φ : A → ℝ)) :=
    hK.of_isClosed_subset ((isClosed_tsupport _).preimage R.continuous_zeroGroupToAlgebra) hφK
  have hφHc : HasCompactSupport ((φ : A → ℝ) ∘ ι) := by
    refine HasCompactSupport.intro hφc fun y hy => ?_
    exact image_eq_zero_of_notMem_tsupport (f := (φ : A → ℝ)) hy
  have hφH : Continuous ((φ : A → ℝ) ∘ ι) :=
    hφ.continuous.comp R.continuous_zeroGroupToAlgebra
  refine ⟨φ, hφ, φ.nonneg', hφc, hφK.trans hKU, ?_⟩
  exact integral_pos_of_integrable_nonneg_nonzero hφH (hφH.integrable_of_hasCompactSupport hφHc)
    (fun _ => φ.nonneg) (x := 1) (by
      simp [φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)])

private theorem norm_integral_mul_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {k f : X → ℝ} (hk : Integrable k μ) {m : ℝ} (hf : ∀ x, k x ≠ 0 → ‖f x‖ ≤ m) :
    ‖∫ x, k x * f x ∂μ‖ ≤ (∫ x, ‖k x‖ ∂μ) * m := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hk.norm.mul_const m) (ae_of_all _ fun x => ?_)
  rw [norm_mul]
  by_cases hx : k x = 0
  · simp [hx]
  · exact mul_le_mul_of_nonneg_left (hf x hx) (norm_nonneg _)

private theorem integral_mul_lower_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {k f : X → ℝ} (hk : Integrable k μ) (hk₀ : ∀ x, 0 ≤ k x)
    (hkf : Integrable (fun x => k x * f x) μ) {m : ℝ} (hf : ∀ x, k x ≠ 0 → m ≤ f x) :
    (∫ x, k x ∂μ) * m ≤ ∫ x, k x * f x ∂μ := by
  rw [← integral_mul_const]
  refine integral_mono (hk.mul_const m) hkf fun x => ?_
  by_cases hx : k x = 0
  · simp [hx]
  · exact mul_le_mul_of_nonneg_left (hf x hx) (hk₀ x)

section Smoothing

variable (μ : Measure R.zeroGroup) [μ.IsMulRightInvariant] [μ.IsInvInvariant]
  [IsFiniteMeasureOnCompacts μ]

omit [IsFiniteMeasureOnCompacts μ] in
private theorem norm_twoSidedKernelSmoothing_le {φ ψ : A → ℝ}
    (hφ : Integrable (φ ∘ ι) μ) (hψ : Integrable (ψ ∘ ι) μ)
    {f : H → ℝ} (g : H) {m : ℝ}
    (hf : ∀ y, φ (ι y) ≠ 0 → ∀ z, ψ (ι z) ≠ 0 → ‖f (y⁻¹ * g * z)‖ ≤ m) :
    ‖R.twoSidedKernelSmoothing μ φ ψ f g‖ ≤
      (∫ y, ‖φ (ι y)‖ ∂μ) * ((∫ z, ‖ψ (ι z)‖ ∂μ) * m) := by
  rw [R.twoSidedKernelSmoothing_eq_integral]
  exact norm_integral_mul_le hφ fun y hy => norm_integral_mul_le hψ (hf y hy)

private theorem twoSidedKernelSmoothing_lower_bound {φ : A → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport (φ ∘ ι)) (hφ₀ : ∀ a, 0 ≤ φ a)
    {f : H → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (g : H) {m : ℝ}
    (hbound : ∀ y, φ (ι y) ≠ 0 → ∀ z, φ (ι z) ≠ 0 → m ≤ f (y⁻¹ * g * z)) :
    (∫ y, φ (ι y) ∂μ) * ((∫ z, φ (ι z) ∂μ) * m) ≤ R.twoSidedKernelSmoothing μ φ φ f g := by
  let := R.t2Space
  let := R.secondCountableTopology_zeroGroup
  have hφH := hφ.continuous.comp R.continuous_zeroGroupToAlgebra
  have hφint := hφH.integrable_of_hasCompactSupport hφc (μ := μ)
  let F (y : H) := R.rightKernelSmoothing μ φ f (y⁻¹ * g)
  have hF : Continuous F :=
    (R.continuous_rightKernelSmoothing μ hφ hf hfc).comp (continuous_inv.mul continuous_const)
  rw [RealReductiveGroup.twoSidedKernelSmoothing, R.leftKernelSmoothing_eq_integral]
  apply integral_mul_lower_bound hφint (fun y => hφ₀ (ι y))
    ((hφH.mul hF).integrable_of_hasCompactSupport hφc.mul_right)
  intro y hy
  change _ ≤ R.rightKernelSmoothing μ φ f (y⁻¹ * g)
  rw [R.rightKernelSmoothing_eq_integral]
  apply integral_mul_lower_bound hφint (fun z => hφ₀ (ι z)) _ (hbound y hy)
  have hfy : Continuous (fun z : H => f (y⁻¹ * g * z)) :=
    hf.comp (continuous_const.mul continuous_id)
  exact (hφH.mul hfy).integrable_of_hasCompactSupport hφc.mul_right

end Smoothing

private theorem seminorm_le_of_orbitalWeight_bound (d : R.IwasawaCoordinates)
    {r s : ℝ} (hs : s ≤ r) {F : H → ℂ} (left right : List R.zeroGroupLieAlgebra)
    (B : ℝ≥0) (hbound : ∀ g, ‖R.mixedInvariantDerivative left right F g‖ ≤
      (B : ℝ) * orbitalWeight R d r g) :
    RealReductiveGroup.schwartzDerivativeSeminorm d left right s F ≤ (B : ℝ≥0∞) := by
  unfold RealReductiveGroup.schwartzDerivativeSeminorm HarishChandraSchwartz.nu
  apply iSup_le
  intro g
  rw [← ofReal_norm, HarishChandraSchwartz.weight, ← ENNReal.ofReal_mul (norm_nonneg _)]
  let a := 1 + R.cartanLength (g : G)
  let Ξ := RealReductiveGroup.sphericalXi d (g : G)
  have ha : 1 ≤ a := by
    change 1 ≤ 1 + R.cartanLength (g : G)
    linarith [R.cartanLength_nonneg (g : G)]
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hΞ : 0 < Ξ := RealReductiveGroup.sphericalXi_pos d _
  have hweight : 0 ≤ Ξ⁻¹ * a ^ s := mul_nonneg (inv_nonneg.mpr hΞ.le) (Real.rpow_nonneg ha₀.le _)
  calc
    _ ≤ ENNReal.ofReal ((B : ℝ) * orbitalWeight R d r g * (Ξ⁻¹ * a ^ s)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hbound g) hweight)
    _ ≤ ENNReal.ofReal ((B : ℝ) * orbitalWeight R d r g * (Ξ⁻¹ * a ^ r)) := by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ha hs) (inv_nonneg.mpr hΞ.le))
        (mul_nonneg B.coe_nonneg (orbitalWeight_pos R d r g).le)
    _ = (B : ℝ≥0∞) := by
      have h : (B : ℝ) * orbitalWeight R d r g * (Ξ⁻¹ * a ^ r) =
          (B : ℝ) * (Ξ * Ξ⁻¹) * (a ^ r * (a ^ r)⁻¹) := by
        change (B : ℝ) * (Ξ * a ^ (-r)) * (Ξ⁻¹ * a ^ r) = _
        rw [Real.rpow_neg ha₀.le]
        ring
      rw [h, mul_inv_cancel₀ hΞ.ne', mul_inv_cancel₀ (Real.rpow_pos_of_pos ha₀ _).ne']
      simp

private theorem exists_orbitalWeight_approximations (hI : R.IsInnerType) (d : R.IwasawaCoordinates)
    (μ : Measure H) [μ.IsHaarMeasure] {r : ℝ} (hr : 0 ≤ r) :
    ∃ (F : ℕ → H → ℝ) (c : ℝ), 0 < c ∧
      (∀ n, Continuous (F n) ∧ HasCompactSupport (F n) ∧ (∀ g, 0 ≤ F n g) ∧
        RealReductiveGroup.schwartzSpace d (fun g => (F n g : ℂ))) ∧
      (∀ g, ∀ᶠ n in atTop, c * orbitalWeight R d r g ≤ F n g) ∧
      ∀ (left right : List R.zeroGroupLieAlgebra) (s : ℝ), s ≤ r →
        ∃ B : ℝ≥0, ∀ n, RealReductiveGroup.schwartzDerivativeSeminorm d left right s
          (fun g => (F n g : ℂ)) ≤ (B : ℝ≥0∞) := by
  let := R.t2Space
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  let := R.isMulRightInvariant_zeroGroup_haar hI μ
  let := R.isInvInvariant_zeroGroup_haar hI μ
  obtain ⟨U, B, hU, hB, hcompare⟩ := exists_orbitalWeight_comparison R hI d hr
  obtain ⟨φ, hφ, hφ₀, hS, hSU, hmass⟩ := exists_orbital_smoothing_kernel R μ hU
  let S := ι ⁻¹' tsupport φ
  have hS_of_nz {ψ : A → ℝ} (hψ : tsupport ψ ⊆ tsupport φ)
      (y : H) (hy : ψ (ι y) ≠ 0) : y ∈ S :=
    hψ (subset_tsupport ψ hy)
  let K := CompactExhaustion.choice H
  have hchoose (n : ℕ) := exists_continuous_one_zero_of_isCompact (K.isCompact n)
    (t := (∅ : Set H)) isClosed_empty (disjoint_empty _)
  choose χ hχ₁ _ hχc hχ using hchoose
  let w := orbitalWeight R d r
  let f (n : ℕ) (g : H) := w g * χ n g
  have hf (n : ℕ) : Continuous (f n) := (continuous_orbitalWeight R d r).mul (χ n).continuous
  have hfc (n : ℕ) : HasCompactSupport (f n) := (hχc n).mul_left
  have hf₀ (n : ℕ) (g : H) : 0 ≤ f n g :=
    mul_nonneg (orbitalWeight_pos R d r g).le (hχ n g).1
  have hfw (n : ℕ) (g : H) : ‖f n g‖ ≤ w g := by
    rw [Real.norm_of_nonneg (hf₀ n g)]
    exact mul_le_of_le_one_right (orbitalWeight_pos R d r g).le (hχ n g).2
  let κ (word : List A) := RealReductiveGroup.iteratedLeftKernelDerivative word φ
  have hκ (word : List A) : ContDiff ℝ ∞ (κ word) :=
    RealReductiveGroup.contDiff_iteratedLeftKernelDerivative hφ word
  have hκc (word : List A) : HasCompactSupport (κ word ∘ ι) :=
    R.hasCompactSupport_iteratedLeftKernelDerivative φ word hS
  have hκint (word : List A) : Integrable (κ word ∘ ι) μ :=
    ((hκ word).continuous.comp R.continuous_zeroGroupToAlgebra).integrable_of_hasCompactSupport
      (hκc word)
  have hκS (word : List A) (y : H) (hy : κ word (ι y) ≠ 0) : y ∈ S :=
    hS_of_nz (RealReductiveGroup.tsupport_iteratedLeftKernelDerivative_subset word φ) y hy
  let F (n : ℕ) := R.twoSidedKernelSmoothing μ φ φ (f n)
  let D (left right : List R.zeroGroupLieAlgebra) (n : ℕ) :=
    R.twoSidedKernelSmoothing μ (κ (right.map fun X => (X : A)))
      (κ (left.map fun X => -(X : A))) (f n)
  have hD (left right : List R.zeroGroupLieAlgebra) (n : ℕ) :
      R.mixedInvariantDerivative left right (fun g => (F n g : ℂ)) = fun g => (D left right n g : ℂ) :=
    R.mixedInvariantDerivative_twoSidedKernelSmoothing μ hI left right hφ hφ hS hS (hf n) (hfc n)
  let mass := ∫ y, φ (ι y) ∂μ
  let c := mass * mass * B⁻¹
  refine ⟨F, c, mul_pos (mul_pos hmass hmass) (inv_pos.mpr hB), ?_, ?_, ?_⟩
  · intro n
    refine ⟨R.continuous_twoSidedKernelSmoothing μ hφ hφ (hκc []) (hf n) (hfc n),
      R.hasCompactSupport_twoSidedKernelSmoothing μ (hκc []) (hκc []) (hfc n),
      ?_, R.isSmoothOnZeroGroup_twoSidedKernelSmoothing μ hI hφ hφ (hκc []) (hf n) (hfc n), ?_⟩
    · intro g
      show 0 ≤ R.twoSidedKernelSmoothing μ φ φ (f n) g
      rw [R.twoSidedKernelSmoothing_eq_integral]
      exact integral_nonneg fun y => mul_nonneg (hφ₀ _) (integral_nonneg fun z =>
        mul_nonneg (hφ₀ _) (hf₀ n _))
    · intro left right s hs
      rw [RealReductiveGroup.schwartzDerivativeSeminorm, hD]
      have hcont : Continuous (D left right n) :=
        R.continuous_twoSidedKernelSmoothing μ (hκ _) (hκ _) (hκc _) (hf n) (hfc n)
      have hcomp : HasCompactSupport (D left right n) :=
        R.hasCompactSupport_twoSidedKernelSmoothing μ (hκc _) (hκc _) (hfc n)
      have hcomp' : HasCompactSupport (fun g => (D left right n g : ℂ)) :=
        hcomp.comp_left Complex.ofReal_zero
      exact nu_lt_top_of_compactSupport (Complex.continuous_ofReal.comp hcont) hcomp' d hs
  · intro g
    have hcompact : IsCompact ((fun p : H × H => p.1⁻¹ * g * p.2) '' (S ×ˢ S)) :=
      (hS.prod hS).image ((continuous_fst.inv.mul continuous_const).mul continuous_snd)
    obtain ⟨N, hN⟩ := K.exists_superset_of_isCompact hcompact
    filter_upwards [eventually_ge_atTop N] with n hn
    have h : mass * (mass * (B⁻¹ * w g)) ≤ F n g := by
      refine twoSidedKernelSmoothing_lower_bound R μ hφ (hκc []) hφ₀ (hf n) (hfc n) g ?_
      intro y hy z hz
      have hyS := hκS [] y hy
      have hzS := hκS [] z hz
      have hmem : y⁻¹ * g * z ∈ K n := K.subset hn (hN ⟨(y, z), ⟨hyS, hzS⟩, rfl⟩)
      have hχone : χ n (y⁻¹ * g * z) = 1 := hχ₁ n hmem
      change B⁻¹ * w g ≤ w (y⁻¹ * g * z) * χ n (y⁻¹ * g * z)
      rw [hχone, mul_one]
      exact (inv_mul_le_iff₀ hB).2 (hcompare y (hSU hyS) z (hSU hzS) g).2
    simpa only [c, w, mul_assoc] using h
  · intro left right s hs
    let l := right.map fun X => (X : A)
    let k := left.map fun X => -(X : A)
    let J (word : List A) := ∫ y, ‖κ word (ι y)‖ ∂μ
    have hJ (word : List A) : 0 ≤ J word := integral_nonneg fun _ => norm_nonneg _
    let E : ℝ≥0 := ⟨J l * J k * B, mul_nonneg (mul_nonneg (hJ l) (hJ k)) hB.le⟩
    refine ⟨E, fun n => seminorm_le_of_orbitalWeight_bound R d hs left right E fun g => ?_⟩
    rw [hD, Complex.norm_real]
    have h : ‖D left right n g‖ ≤ J l * (J k * (B * w g)) := by
      refine norm_twoSidedKernelSmoothing_le R μ (hκint l) (hκint k) g ?_
      intro y hy z hz
      exact (hfw n _).trans (hcompare y (hSU (hκS l y hy)) z (hSU (hκS k z hz)) g).1
    change ‖D left right n g‖ ≤ (J l * J k * B) * w g
    simpa only [mul_assoc] using h

/-- A tempered bound on the positive compactly supported tests implies
integrability of the orbital weight for a sufficiently large exponent. -/
theorem regularOrbitalWeightIntegrableReduction :
    RegularOrbitalWeightIntegrableReductionStatement R := by
  intro htempered hI d μ hμ γ hγ
  let := hμ
  obtain ⟨m, left, right, s, hbound⟩ := htempered hI d μ hμ γ hγ
  let r := ∑ i, max 0 (s i)
  have hr : 0 ≤ r := Finset.sum_nonneg fun i _ => le_max_left 0 (s i)
  have hrs (i : Fin m) : s i ≤ r :=
    (le_max_right 0 (s i)).trans
      (Finset.single_le_sum (f := fun i => max 0 (s i)) (fun j _ => le_max_left 0 (s j))
        (Finset.mem_univ i))
  obtain ⟨F, c, hc, hF, hlower, hseminorm⟩ := exists_orbitalWeight_approximations R hI d μ hr
  choose B hB using fun i : Fin m => hseminorm (left i) (right i) (s i) (hrs i)
  refine ⟨r, hr, fun measures => ?_⟩
  obtain ⟨C, hC⟩ := hbound measures
  let ν := measures.quotient
  let w := twistedOrbitFunction (MonoidHom.id H) γ (orbitalWeight R d r)
  let W := fun q => ‖w q‖ₑ
  let Fq (n : ℕ) := twistedOrbitFunction (MonoidHom.id H) γ (F n)
  let V (n : ℕ) := fun q => ‖Fq n q‖ₑ
  have hW : Continuous w := continuous_twistedOrbitFunction_id γ (continuous_orbitalWeight R d r)
  have hV (n : ℕ) : Measurable (V n) :=
    (continuous_twistedOrbitFunction_id γ (hF n).1).measurable.enorm
  let M := (C : ℝ≥0∞) * ∑ i, (B i : ℝ≥0∞)
  have hM : M < ⊤ :=
    ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.coe_lt_top)
  have hupper (n : ℕ) : ∫⁻ q, V n q ∂ν ≤ M :=
    (hC (F n) (hF n).2.2.1 (hF n).2.1 (hF n).2.2.2).trans
      (mul_le_mul_right (Finset.sum_le_sum fun i _ => hB i n) _)
  have hpointwise (q : Langlands.QuotientIntegration.LeftQuotient
      (Langlands.TraceFormula.twistedCentralizer (MonoidHom.id H) γ)) :
      ENNReal.ofReal c * W q ≤ liminf (fun n => V n q) atTop := by
    induction q using Quotient.inductionOn with
    | h x =>
      let g := x⁻¹ * γ * x
      refine le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [hlower g] with n hn
      change ENNReal.ofReal c * ‖orbitalWeight R d r g‖ₑ ≤ ‖F n g‖ₑ
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (orbitalWeight_pos R d r g).le,
        Real.norm_of_nonneg ((hF n).2.2.1 g), ← ENNReal.ofReal_mul hc.le]
      exact ENNReal.ofReal_le_ofReal hn
  have hFatou : ENNReal.ofReal c * (∫⁻ q, W q ∂ν) ≤ M := calc
    _ = ∫⁻ q, ENNReal.ofReal c * W q ∂ν :=
      (lintegral_const_mul _ hW.measurable.enorm).symm
    _ ≤ ∫⁻ q, liminf (fun n => V n q) atTop ∂ν := lintegral_mono hpointwise
    _ ≤ liminf (fun n => ∫⁻ q, V n q ∂ν) atTop := lintegral_liminf_le hV
    _ ≤ M := (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
      (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hupper))
  refine ⟨hW.aestronglyMeasurable, ?_⟩
  change (∫⁻ q, W q ∂ν) < ⊤
  apply lt_top_iff_ne_top.mpr
  intro htop
  have hc' : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  rw [htop, ENNReal.mul_top hc'] at hFatou
  exact (not_le_of_gt hM) hFatou

end Langlands.RealReductive
