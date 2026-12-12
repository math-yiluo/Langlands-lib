import Langlands.Representation.RealReductive.CartanCharacterWeightIntegrability
import Langlands.Representation.RealReductive.CartanOrbitalWeightMajorants
import Langlands.Representation.RealReductive.SphericalXiWeightTranslation
import Langlands.Representation.RealReductive.ZeroGroupSmoothingCutoffs
import Langlands.Representation.RealReductive.ZeroGroupSmoothingEstimates

/-! # Positive Schwartz majorants for the spherical weight -/

noncomputable section

set_option autoImplicit false

open Langlands.LinearLieGroup Langlands.QuotientIntegration MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff ENNReal Langlands.RealReductive NNReal

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

local notation "ι" => R.zeroGroupToAlgebra

/-- An increasing sequence of nonnegative smooth tests that dominates `W` pointwise.
Every mixed invariant derivative is continuous and compactly supported, and its
norm is bounded by a fixed multiple of `W` uniformly in the sequence. -/
def IsSmoothMajorizingSequence (W : R.zeroGroup → ℝ) (f : ℕ → R.zeroGroup → ℝ) : Prop :=
  Monotone f ∧ (∀ j g, 0 ≤ f j g) ∧ (∀ g, ∃ j, W g ≤ f j g) ∧
    (∀ j, R.IsSmoothOnZeroGroup (fun g => (f j g : ℂ))) ∧
    (∀ j (left right : List R.zeroGroupLieAlgebra),
      Continuous (R.mixedInvariantDerivative left right (fun g => (f j g : ℂ))) ∧
      HasCompactSupport (R.mixedInvariantDerivative left right (fun g => (f j g : ℂ)))) ∧
    ∀ left right : List R.zeroGroupLieAlgebra, ∃ B : ℝ, 0 ≤ B ∧ ∀ j g,
      ‖R.mixedInvariantDerivative left right (fun x => (f j x : ℂ)) g‖ ≤ B * W g

set_option maxHeartbeats 450000 in
/-- A nonnegative continuous weight with two-sided compact translate bounds has
increasing positive smooth majorants, with each mixed derivative bounded by a
multiple of the weight uniformly in the sequence. -/
theorem exists_smoothing_majorants (hI : R.IsInnerType) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    {W : R.zeroGroup → ℝ} (hW : Continuous W) (hW₀ : ∀ g, 0 ≤ W g)
    (hTranslate : HasCompactTranslateBounds W) :
    ∃ f : ℕ → R.zeroGroup → ℝ, R.IsSmoothMajorizingSequence W f := by
  let := R.t2Space
  let := R.isMulRightInvariant_zeroGroup_haar hI μ
  let := R.isInvInvariant_zeroGroup_haar hI μ
  obtain ⟨φ, hφ, hφ₀, hK, hMass⟩ := R.exists_normalized_zeroGroupKernel hI μ
  let K := ι ⁻¹' tsupport φ
  obtain ⟨C, hC, hBound⟩ := hTranslate (hK.image (continuous_inv : Continuous (Inv.inv : R.zeroGroup → _))) hK
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  obtain ⟨c, hc, hcc, hc01, hcOne⟩ := R.exists_monotone_zeroGroupCutoffs
  let F (j : ℕ) (g : R.zeroGroup) := C * W g * c j g
  let f (j : ℕ) := R.twoSidedKernelSmoothing μ φ φ (F j)
  have hF (j : ℕ) : Continuous (F j) := (continuous_const.mul hW).mul (hcc j).1
  have hFc (j : ℕ) : HasCompactSupport (F j) :=
    (hcc j).2.mul_left (f := fun g => C * W g)
  have hFs (j : ℕ) (g : R.zeroGroup) : 0 ≤ F j g :=
    mul_nonneg (mul_nonneg hC₀ (hW₀ g)) (hc01 j g).1
  have hφs (y : R.zeroGroup) (hy : y ∉ K) : φ (ι y) = 0 :=
    image_eq_zero_of_notMem_tsupport hy
  have hφc : HasCompactSupport (φ ∘ ι) := HasCompactSupport.intro hK hφs
  have hConst (b : ℝ) (g : R.zeroGroup) :
      R.twoSidedKernelSmoothing μ φ φ (fun _ => b) g = b := by
    rw [R.twoSidedKernelSmoothing_const, hMass, one_mul, one_mul]
  have hCompare {p q : R.zeroGroup → ℝ} (hp : Continuous p) (hq : Continuous q)
      (hpc : HasCompactSupport p ∨ ∃ b, p = fun _ => b)
      (hqc : HasCompactSupport q ∨ ∃ b, q = fun _ => b)
      (g : R.zeroGroup) (hle : ∀ y ∈ K, ∀ z ∈ K, p (y⁻¹ * g * z) ≤ q (y⁻¹ * g * z)) :
      R.twoSidedKernelSmoothing μ φ φ p g ≤ R.twoSidedKernelSmoothing μ φ φ q g :=
    R.twoSidedKernelSmoothing_le_of_sample_le μ hφ hφ hK hK hφs hφs hφ₀ hφ₀ hp hq hpc hqc g hle
  refine ⟨f, ?_, ?_, ?_, fun j => R.isSmoothOnZeroGroup_twoSidedKernelSmoothing μ hI hφ hφ hφc
    (hF j) (hFc j), ?_, ?_⟩
  · intro j k hjk g
    exact hCompare (hF j) (hF k) (Or.inl (hFc j)) (Or.inl (hFc k)) g fun y _ z _ =>
      mul_le_mul_of_nonneg_left (hc hjk (y⁻¹ * g * z)) (mul_nonneg hC₀ (hW₀ _))
  · intro j g
    rw [← hConst 0 g]
    exact hCompare continuous_const (hF j) (Or.inr ⟨0, rfl⟩) (Or.inl (hFc j)) g fun y _ z _ =>
      hFs j (y⁻¹ * g * z)
  · intro g
    let sample (p : R.zeroGroup × R.zeroGroup) := p.1⁻¹ * g * p.2
    have hSample : IsCompact (sample '' (K ×ˢ K)) :=
      (hK.prod hK).image ((continuous_fst.inv.mul continuous_const).mul continuous_snd)
    obtain ⟨j, hj⟩ := hcOne _ hSample
    refine ⟨j, ?_⟩
    rw [← hConst (W g) g]
    refine hCompare continuous_const (hF j) (Or.inr ⟨W g, rfl⟩) (Or.inl (hFc j)) g
      fun y hy z hz => ?_
    have he : c j (y⁻¹ * g * z) = 1 := hj ⟨(y, z), ⟨hy, hz⟩, rfl⟩
    simpa only [F, he, mul_one] using (hBound (mem_image_of_mem Inv.inv hy) hz g).2
  · intro j left right
    rw [R.mixedInvariantDerivative_twoSidedKernelSmoothing μ hI left right hφ hφ hK hK (hF j) (hFc j)]
    have hl := R.hasCompactSupport_iteratedLeftKernelDerivative φ (right.map fun X => (X : A)) hK
    have hr := R.hasCompactSupport_iteratedLeftKernelDerivative φ (left.map fun X => -(X : A)) hK
    exact ⟨Complex.continuous_ofReal.comp (R.continuous_twoSidedKernelSmoothing μ
      (contDiff_iteratedLeftKernelDerivative hφ _) (contDiff_iteratedLeftKernelDerivative hφ _) hr
      (hF j) (hFc j)),
      (R.hasCompactSupport_twoSidedKernelSmoothing μ hl hr (hFc j)).comp_left Complex.ofReal_zero⟩
  · intro left right
    let L := iteratedLeftKernelDerivative (right.map fun X => (X : A)) φ
    let N := iteratedLeftKernelDerivative (left.map fun X => -(X : A)) φ
    let l := R.zeroGroupKernelAbsMass μ L
    let n := R.zeroGroupKernelAbsMass μ N
    have hl : 0 ≤ l := R.zeroGroupKernelAbsMass_nonneg μ L
    have hn : 0 ≤ n := R.zeroGroupKernelAbsMass_nonneg μ N
    refine ⟨l * n * (C * C), mul_nonneg (mul_nonneg hl hn) (mul_nonneg hC₀ hC₀), fun j g => ?_⟩
    rw [R.mixedInvariantDerivative_twoSidedKernelSmoothing μ hI left right hφ hφ hK hK (hF j) (hFc j),
      Complex.norm_real]
    have hLs (y : R.zeroGroup) (hy : y ∉ K) : L (ι y) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hz => hy (tsupport_iteratedLeftKernelDerivative_subset _ φ hz))
    have hNs (z : R.zeroGroup) (hz : z ∉ K) : N (ι z) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hy => hz (tsupport_iteratedLeftKernelDerivative_subset _ φ hy))
    have hFw (y : R.zeroGroup) (hy : y ∈ K) (z : R.zeroGroup) (hz : z ∈ K) :
        ‖F j (y⁻¹ * g * z)‖ ≤ C * C * W g := by
      let x := y⁻¹ * g * z
      have hx : W x ≤ C * W g := (hBound (mem_image_of_mem Inv.inv hy) hz g).1
      rw [Real.norm_of_nonneg (hFs j x)]
      calc
        F j x ≤ C * W x := mul_le_of_le_one_right (mul_nonneg hC₀ (hW₀ x)) (hc01 j x).2
        _ ≤ C * (C * W g) := mul_le_mul_of_nonneg_left hx hC₀
        _ = C * C * W g := (mul_assoc _ _ _).symm
    have h := R.norm_twoSidedKernelSmoothing_le μ (φ := L) (ψ := N)
      (contDiff_iteratedLeftKernelDerivative hφ _) (contDiff_iteratedLeftKernelDerivative hφ _)
      hK hK hLs hNs (hF j) (hFc j) g hFw
    simpa only [l, n, mul_assoc] using h

private theorem schwartzDerivativeSeminorm_le_of_weighted_norm (d : R.IwasawaCoordinates)
    (left right : List R.zeroGroupLieAlgebra) (s : ℝ) (f : R.zeroGroup → ℂ) {b : ℝ}
    (h : ∀ g, ‖R.mixedInvariantDerivative left right f g‖ *
      ((sphericalXi d (g : G))⁻¹ * (1 + R.cartanLength (g : G)) ^ s) ≤ b) :
    schwartzDerivativeSeminorm d left right s f ≤ ENNReal.ofReal b := by
  refine iSup_le fun g => ?_
  rw [← ofReal_norm, HarishChandraSchwartz.weight, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (h g)

private theorem schwartzDerivativeSeminorm_lt_top_of_compact (d : R.IwasawaCoordinates)
    (left right : List R.zeroGroupLieAlgebra) (s : ℝ) (f : R.zeroGroup → ℂ)
    (hD : Continuous (R.mixedInvariantDerivative left right f))
    (hDc : HasCompactSupport (R.mixedInvariantDerivative left right f)) :
    schwartzDerivativeSeminorm d left right s f < ⊤ := by
  let D := R.mixedInvariantDerivative left right f
  let w (g : R.zeroGroup) := (sphericalXi d (g : G))⁻¹ * (1 + R.cartanLength (g : G)) ^ s
  have hw : Continuous w := by
    have hBase (g : R.zeroGroup) : 0 < 1 + R.cartanLength (g : G) :=
      add_pos_of_pos_of_nonneg zero_lt_one (R.cartanLength_nonneg _)
    have hXi : Continuous (fun g : R.zeroGroup => sphericalXi d (g : G)) :=
      (continuous_sphericalXi d).comp continuous_subtype_val
    have hL : Continuous (fun g : R.zeroGroup => 1 + R.cartanLength (g : G)) :=
      continuous_const.add (R.continuous_cartanLength_of_traceForm.comp continuous_subtype_val)
    exact (hXi.inv₀ (fun g => (sphericalXi_pos d (g : G)).ne')).mul
      (hL.rpow_const fun g => Or.inl (hBase g).ne')
  have hK : IsCompact (tsupport D) := hDc
  have hCont : Continuous (fun g => ‖D g‖ * w g) := hD.norm.mul hw
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hCont.continuousOn
  refine (R.schwartzDerivativeSeminorm_le_of_weighted_norm d left right s f (b := max 0 M) ?_).trans_lt
    ENNReal.ofReal_lt_top
  intro g
  by_cases hg : g ∈ tsupport D
  · exact (le_abs_self (‖D g‖ * w g)).trans
      ((by simpa only [Real.norm_eq_abs] using hM g hg : |‖D g‖ * w g| ≤ M).trans (le_max_right _ _))
  · have hzero : D g = 0 := image_eq_zero_of_notMem_tsupport hg
    change ‖D g‖ * w g ≤ max 0 M
    simp [hzero]

/-- A spherical weight with sufficient power decay admits positive Schwartz
majorants with uniform bounds in any prescribed finite family of seminorms. -/
theorem exists_sphericalXiWeight_schwartzMajorants (hI : R.IsInnerType) (d : R.IwasawaCoordinates)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] {n : ℕ}
    (left right : Fin n → List R.zeroGroupLieAlgebra) (s : Fin n → ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ HasSchwartzMajorizingSequence d (sphericalXiWeight d r) left right s := by
  let r := ∑ i : Fin n, max 0 (s i)
  have hr : 0 ≤ r := Finset.sum_nonneg fun i _ => le_max_left _ _
  have hs (i : Fin n) : s i ≤ r := (le_max_right 0 (s i)).trans
    (Finset.single_le_sum (f := fun i => max 0 (s i)) (fun j _ => le_max_left _ _) (Finset.mem_univ i))
  let W (g : R.zeroGroup) := sphericalXi d (g : G) * (1 + R.cartanLength (g : G)) ^ (-r)
  have hW : Continuous W := by
    simpa only [W, sphericalXiWeight, Complex.ofReal_re, Function.comp_def] using
      Complex.continuous_re.comp (continuous_sphericalXiWeight d r)
  have hBase (g : R.zeroGroup) : 1 ≤ 1 + R.cartanLength (g : G) :=
    le_add_of_nonneg_right (R.cartanLength_nonneg _)
  have hW₀ (g : R.zeroGroup) : 0 ≤ W g :=
    mul_nonneg (sphericalXi_pos d (g : G)).le (Real.rpow_nonneg (zero_le_one.trans (hBase g)) _)
  have hTranslate : HasCompactTranslateBounds W := by
    change HasCompactTranslateBounds
      ((fun g : G => sphericalXi d g * (1 + R.cartanLength g) ^ (-r)) ∘ R.zeroGroup.subtype)
    intro S T hS hT
    exact HasCompactTranslateBounds.comp
      (W := fun g : G => sphericalXi d g * (1 + R.cartanLength g) ^ (-r))
      (R.hasCompactTranslateBounds_sphericalWeight hI d hr) R.zeroGroup.subtype continuous_subtype_val
      (S := S) (T := T) hS hT
  obtain ⟨f, hfMono, hfNonneg, hfDom, hfSmooth, hfCompact, hfBound⟩ :=
    R.exists_smoothing_majorants hI μ hW hW₀ hTranslate
  choose B hB₀ hB using fun i : Fin n => hfBound (left i) (right i)
  refine ⟨r, hr, f, fun i => ⟨B i, hB₀ i⟩, hfMono, hfNonneg, ?_, ?_, ?_⟩
  · intro g
    obtain ⟨j, hj⟩ := hfDom g
    have he : ‖sphericalXiWeight d r g‖ₑ = ENNReal.ofReal (W g) := by
      rw [← ofReal_norm, sphericalXiWeight, Complex.norm_real]
      exact congrArg ENNReal.ofReal (Real.norm_of_nonneg (hW₀ g))
    rw [he]
    exact (ENNReal.ofReal_le_ofReal hj).trans (le_iSup (fun k => ENNReal.ofReal (f k g)) j)
  · intro j
    exact ⟨hfSmooth j, fun l r s _ => R.schwartzDerivativeSeminorm_lt_top_of_compact d l r s _
        (hfCompact j l r).1 (hfCompact j l r).2⟩
  · intro j i
    let b : ℝ≥0 := ⟨B i, hB₀ i⟩
    have hcoe : ENNReal.ofReal (B i) = (b : ℝ≥0∞) := @ENNReal.ofReal_coe_nnreal b
    change schwartzDerivativeSeminorm d (left i) (right i) (s i) (fun g => (f j g : ℂ)) ≤
      (b : ℝ≥0∞)
    rw [← hcoe]
    apply R.schwartzDerivativeSeminorm_le_of_weighted_norm
    intro g
    let x := 1 + R.cartanLength (g : G)
    let ξ := sphericalXi d (g : G)
    have hx : 0 < x := zero_lt_one.trans_le (hBase g)
    have hξ : 0 < ξ := sphericalXi_pos d (g : G)
    have hWeight : W g * (ξ⁻¹ * x ^ (s i)) ≤ 1 := by
      calc
        W g * (ξ⁻¹ * x ^ (s i)) = x ^ (-r + s i) := by
          change (ξ * x ^ (-r)) * (ξ⁻¹ * x ^ (s i)) = _
          rw [Real.rpow_add hx]
          calc
            _ = (ξ * ξ⁻¹) * (x ^ (-r) * x ^ (s i)) := by ring
            _ = _ := by rw [mul_inv_cancel₀ hξ.ne', one_mul]
        _ ≤ x ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (hBase g) (by linarith [hs i])
        _ = 1 := Real.rpow_zero _
    calc
      _ ≤ (B i * W g) * (ξ⁻¹ * x ^ (s i)) :=
        mul_le_mul_of_nonneg_right (hB i j g) (mul_nonneg (inv_nonneg.mpr hξ.le) (Real.rpow_nonneg hx.le _))
      _ = B i * (W g * (ξ⁻¹ * x ^ (s i))) := mul_assoc _ _ _
      _ ≤ B i := mul_le_of_le_one_right (hB₀ i) hWeight

/-- The rank-one order-zero orbital estimate yields integrability and a uniform
normalized orbital bound for a sufficiently decaying spherical weight. -/
theorem exists_normalizedAbsoluteCartanOrbitalIntegral_sphericalXiWeight_bound
    (hReg : InvariantIntegralRegularityRankOneStatement.{u, v})
    (hR : R.IsConnectedRealPoints) (hRank : R.HasSplitRankAtMostOne)
    {𝔥 : LieSubalgebra ℝ R.lieAlgebra} (h𝔥 : R.IsThetaStableCartan 𝔥) (d : R.IwasawaCoordinates)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥)))
    (hComp : IsCompatible (R.cartanSubgroup 𝔥) μ μH ν) :
    ∃ r : ℝ, 0 ≤ r ∧ ∃ K : ℝ, ∀ h : R.cartanSubgroup 𝔥, R.IsRegular (h : G) →
      Integrable (centralizingOrbitFunction (R.cartanSubgroup 𝔥) (h : R.zeroGroup)
        (sphericalXiWeight d r)) ν ∧
      R.normalizedAbsoluteCartanOrbitalIntegral 𝔥 ν (sphericalXiWeight d r) h ≤ K :=
  R.exists_normalizedAbsoluteCartanOrbitalIntegral_bound_of_majorants hReg hR hRank h𝔥 d μ μH ν
    hComp (sphericalXiWeight d) (continuous_sphericalXiWeight d) fun _ left right t =>
      R.exists_sphericalXiWeight_schwartzMajorants (connectedRealPointsInnerType A G R hR) d μ
        left right t

end Langlands.RealReductive.RealReductiveGroup
