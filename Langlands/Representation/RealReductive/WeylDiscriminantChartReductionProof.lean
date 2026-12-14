import Langlands.Representation.RealReductive.WeylDiscriminantChartReductionStatement
import Langlands.Representation.RealReductive.LocalJacobianVolumeBoundProof
import Langlands.Representation.RealReductive.PolynomialRegularFibreBoundProof
import Langlands.Representation.RealReductive.InnerTypeRegularHaarProof
import Langlands.Representation.RealReductive.CartanConjugationSections
import Langlands.Representation.RealReductive.CartanLengthGeometry
import Langlands.Representation.RealReductive.SphericalFunctionProduct
import Langlands.Representation.RealReductive.ZeroGroupHaar
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Analysis.PSeries

open MeasureTheory Set Topology Filter Metric
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

open RealReductiveGroup

private theorem chartBallBound (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup)
    (h : R.HasWeylDiscriminantCharts d μ) :
    ∃ c a : ℝ, 0 ≤ c ∧ 0 ≤ a ∧ ∀ n : ℕ,
      (∫⁻ x in {x : R.zeroGroup | R.IsRegular (x : G) ∧ R.cartanLength (x : G) < n + 1},
        ENNReal.ofReal (sphericalXi d (x : G) / Real.sqrt |R.weylDiscriminant (x : G)|) ∂μ) ≤
        ENNReal.ofReal (c * (n + 1 : ℝ) ^ a) := by
  have := R.secondCountableTopology_zeroGroup
  obtain ⟨E, F, _, _, _, _, _, _, p, π, hp, m, K, C, b, hK, hC, hb, h⟩ := h
  obtain ⟨N, hN⟩ := polynomialRegularFibreBound E F p hp
  let B := ball (0 : Fin m → ℝ) 1
  have hB : volume B ≠ ∞ := (measure_ball_lt_top).ne
  let w (x : R.zeroGroup) := ENNReal.ofReal
    (sphericalXi d (x : G) / Real.sqrt |R.weylDiscriminant (x : G)|)
  refine ⟨C * K * (C * N * (volume B).toReal), b + b, by positivity, by positivity, ?_⟩
  intro n
  obtain ⟨k, L, z, hk, hc⟩ := h n
  let S := {x : R.zeroGroup | R.IsRegular (x : G) ∧ R.cartanLength (x : G) < n + 1}
  have hs : MeasurableSet S := (R.isOpen_regularZeroGroup.inter
    (isOpen_lt (R.continuous_cartanLength_of_traceForm.comp continuous_subtype_val)
      (continuous_const (y := (n : ℝ) + 1)))).measurableSet
  let Y (t : Fin m → ℝ) (i : Fin k) :=
    {y | L i (p y) = z i t ∧ Function.Injective (L i ∘ fderiv ℝ p y)}
  let r (t : Fin m → ℝ) := ⋃ i, π '' Y t i
  have hr (t) (_ : t ∈ B) : (r t).Finite ∧ (r t).ncard ≤ k * N := by
    refine ⟨finite_iUnion fun i => (hN (L i) (z i t)).1.image π, ?_⟩
    calc
      _ ≤ ∑ i, (π '' Y t i).ncard := ncard_iUnion_le_of_fintype _
      _ ≤ ∑ _ : Fin k, N := Finset.sum_le_sum fun i _ =>
        (Set.ncard_image_le (hN (L i) (z i t)).1).trans (hN (L i) (z i t)).2
      _ = k * N := by simp
  let H := C * (n + 1 : ℝ) ^ b
  have hH : 0 < H := by unfold H; positivity
  change (∫⁻ x in S, w x ∂μ) ≤ _
  rw [← withDensity_apply _ hs]
  calc
    μ.withDensity w S ≤ (ENNReal.ofReal H * ENNReal.ofReal K) * (↑(k * N) * volume B) := by
      apply localJacobianVolumeBound R.zeroGroup (Fin m → ℝ) μ volume inferInstance w S B
        isOpen_ball.measurableSet r (k * N) hr K H hK hH
      intro x hx
      obtain ⟨i, φ, ψ, hφ, h0, ho, hm, hy, hnorm, hψ, hdet⟩ := hc x hx.1 hx.2
      have hd : 0 < Real.sqrt |R.weylDiscriminant (x : G)| :=
        Real.sqrt_pos.mpr (abs_pos.mpr hx.1)
      refine ⟨?_, φ, ψ, hφ, h0, ho, hm, ?_, hψ, ?_⟩
      · exact ENNReal.continuous_ofReal.continuousAt.comp
          (((continuous_sphericalXi d).comp continuous_subtype_val).continuousAt.div
            (R.continuous_weylDiscriminant.comp continuous_subtype_val).abs.sqrt.continuousAt
            hd.ne')
      · have hb' : ψ 0 ∈ B := mem_ball_zero_iff.mpr hnorm
        filter_upwards [hy, hψ.continuousAt (isOpen_ball.mem_nhds hb')] with t ht ht'
        obtain ⟨y, he, he', hi⟩ := ht
        exact ⟨ht', mem_iUnion.mpr ⟨i, y, ⟨he', hi⟩, he⟩⟩
      · unfold w
        rw [← ENNReal.ofReal_mul hH.le, ENNReal.ofReal_lt_ofReal_iff_of_nonneg
          (div_nonneg (sphericalXi_pos d _).le hd.le)]
        exact (div_lt_iff₀ hd).mpr hdet
    _ = ENNReal.ofReal (H * K * ((k : ℝ) * N * (volume B).toReal)) := by
      rw [ENNReal.ofReal_mul (mul_nonneg hH.le hK.le), ENNReal.ofReal_mul hH.le,
        ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)), ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_toReal hB, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, Nat.cast_mul]
    _ ≤ ENNReal.ofReal (H * K * (H * N * (volume B).toReal)) := by
      have : (k : ℝ) ≤ H := hk
      gcongr
    _ = _ := by
      rw [Real.rpow_add (by positivity : 0 < (n : ℝ) + 1)]
      unfold H
      ring_nf

/-- The polynomially many local coordinate choices and the polynomial loss
in the Jacobian bound can both be absorbed by a Cartan length weight. -/
theorem weylDiscriminantChartReduction : WeylDiscriminantChartReductionStatement R := by
  intro h hI d μ hμ
  obtain ⟨c, a, hc, ha, hball⟩ := chartBallBound R d μ (h hI d μ hμ)
  let r := a + 2
  have hr : 0 ≤ r := by unfold r; positivity
  refine ⟨r, hr, ?_⟩
  let σ (x : R.zeroGroup) := R.cartanLength (x : G)
  have hσ : Continuous σ := R.continuous_cartanLength_of_traceForm.comp continuous_subtype_val
  let w (x : R.zeroGroup) := ENNReal.ofReal
    (sphericalXi d (x : G) / Real.sqrt |R.weylDiscriminant (x : G)|)
  let F (x : R.zeroGroup) := ENNReal.ofReal (sphericalXi d (x : G) * (1 + σ x) ^ (-r)) *
    (ENNReal.ofReal (Real.sqrt |R.weylDiscriminant (x : G)|))⁻¹
  let S (n : ℕ) := {x : R.zeroGroup | R.IsRegular (x : G) ∧ (n : ℝ) ≤ σ x ∧ σ x < n + 1}
  have hs (n : ℕ) : MeasurableSet (S n) := R.isOpen_regularZeroGroup.measurableSet.inter
    ((measurableSet_le measurable_const hσ.measurable).inter
      (measurableSet_lt hσ.measurable measurable_const))
  have hu : ∀ᵐ x ∂μ, x ∈ ⋃ n, S n := by
    filter_upwards [(innerTypeRegularHaar R hI).2 μ hμ] with x hx
    exact mem_iUnion.mpr ⟨⌊σ x⌋₊, hx, Nat.floor_le (R.cartanLength_nonneg _),
      Nat.lt_floor_add_one (σ x)⟩
  let P (n : ℕ) := c * (n + 1 : ℝ) ^ (-2 : ℝ)
  have hP (n) : 0 ≤ P n := by unfold P; positivity
  have hb (n : ℕ) : (∫⁻ x in S n, F x ∂μ) ≤ ENNReal.ofReal (P n) := by
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    let q := ENNReal.ofReal ((n + 1 : ℝ) ^ (-r))
    have he (x) (hx : x ∈ S n) : F x ≤ q * w x := by
      have hd : 0 < Real.sqrt |R.weylDiscriminant (x : G)| :=
        Real.sqrt_pos.mpr (abs_pos.mpr hx.1)
      have hx' : (n : ℝ) + 1 ≤ 1 + σ x := by rw [add_comm]; exact add_le_add_right hx.2.1 _
      have hp := Real.rpow_le_rpow_of_nonpos hpos hx' (neg_nonpos.mpr hr)
      unfold F q w
      rw [ENNReal.ofReal_mul (sphericalXi_pos d _).le, ENNReal.ofReal_div_of_pos hd,
        div_eq_mul_inv, ← mul_assoc, mul_comm (ENNReal.ofReal ((n + 1 : ℝ) ^ (-r)))]
      gcongr
    calc
      _ ≤ ∫⁻ x in S n, q * w x ∂μ := setLIntegral_mono' (hs n) he
      _ = q * ∫⁻ x in S n, w x ∂μ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ q * ENNReal.ofReal (c * (n + 1 : ℝ) ^ a) := by
        apply mul_le_mul_right _ q
        refine le_trans (lintegral_mono_set ?_) (hball n)
        exact fun x hx => ⟨hx.1, hx.2.2⟩
      _ = _ := by
        unfold q P
        rw [← ENNReal.ofReal_mul (by positivity), mul_left_comm, ← Real.rpow_add hpos,
          show -r + a = -2 by unfold r; ring]
  have hsum : Summable P := by
    have hp : (-2 : ℝ) < -1 := by norm_num
    simpa only [P, Nat.cast_add, Nat.cast_one] using
      ((summable_nat_add_iff 1).2 (Real.summable_nat_rpow.mpr hp)).mul_left c
  calc
    (∫⁻ x, F x ∂μ) = ∫⁻ x in ⋃ n, S n, F x ∂μ := by rw [Measure.restrict_eq_self_of_ae_mem hu]
    _ ≤ ∑' n, ∫⁻ x in S n, F x ∂μ := lintegral_iUnion_le _ _
    _ ≤ ∑' n, ENNReal.ofReal (P n) := ENNReal.tsum_le_tsum hb
    _ = ENNReal.ofReal (∑' n, P n) := (ENNReal.ofReal_tsum_of_nonneg hP hsum).symm
    _ < ∞ := ENNReal.ofReal_lt_top

end Langlands.RealReductive
