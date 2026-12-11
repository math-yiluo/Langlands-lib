import Langlands.Representation.RealReductive.CartanLengthShellVolume
import Langlands.Representation.RealReductive.IwasawaPositiveRootBasis
import Langlands.Representation.RealReductive.SphericalFunctionProduct
import Langlands.Representation.RealReductive.SphericalXiChamberPolynomialBound
import Langlands.Representation.RealReductive.XiSquareWeightIntegrableStatement
import Mathlib.Analysis.PSeries

/-! # Squared spherical function with a Cartan length weight -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (d : R.IwasawaCoordinates)
  [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

private theorem integrable_of_chamber_and_shells {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (R.iwasawaNilpotentSpace (d.direction : R.lieAlgebra)))
    (α : Fin n → Module.Dual ℝ d.split) (μ : Measure R.zeroGroup)
    (hpos : ∀ i, 0 < α i d.direction)
    (hroot : ∀ i (H : d.split),
      ⁅(H : R.lieAlgebra), (b i : R.lieAlgebra)⁆ = α i H • (b i : R.lieAlgebra))
    (hrho : ∀ H : d.split, 2 * d.rho H = ∑ i, α i H)
    (hμ : μ.IsHaarMeasure)
    (hXi : d.SphericalXiChamberPolynomialBoundStatement)
    (hVolume : d.CartanLengthShellVolumeStatement) :
    ∃ r₀ : ℝ, ∀ r : ℝ, r₀ ≤ r →
      Integrable (fun g : R.zeroGroup =>
        sphericalXi d (g : G) ^ 2 * (1 + R.cartanLength (g : G)) ^ (-r)) μ := by
  obtain ⟨C, q, hC, hXi⟩ := hXi b α hpos hroot
  obtain ⟨-, hcover, V, D, hV, hD, hmass, hfinite⟩ := hVolume b α hpos hroot hrho μ hμ
  let m := Module.finrank ℝ (d.split.toSubmodule ⊓ R.lieZeroGroup : Submodule ℝ R.lieAlgebra)
  refine ⟨(q : ℝ) * 2 + (m : ℝ) + 3, fun r hr => ?_⟩
  have hr₀ : 0 ≤ r := le_trans (by positivity) hr
  let f (g : R.zeroGroup) : ℝ :=
    sphericalXi d (g : G) ^ 2 * (1 + R.cartanLength (g : G)) ^ (-r)
  have hbase (g : R.zeroGroup) : 0 < 1 + R.cartanLength (g : G) :=
    add_pos_of_pos_of_nonneg zero_lt_one (R.cartanLength_nonneg _)
  have hf₀ (g : R.zeroGroup) : 0 ≤ f g :=
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hbase g).le _)
  have hlength : Continuous (fun g : R.zeroGroup => 1 + R.cartanLength (g : G)) :=
    continuous_const.add (R.continuous_cartanLength_of_traceForm.comp continuous_subtype_val)
  have hweight : Continuous (fun g : R.zeroGroup => (1 + R.cartanLength (g : G)) ^ (-r)) := by
    refine continuous_iff_continuousAt.mpr fun g => ?_
    exact hlength.continuousAt.rpow_const (Or.inl (hbase g).ne')
  have hf : Continuous f :=
    ((continuous_sphericalXi d).comp continuous_subtype_val).pow 2 |>.mul hweight
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf₀)]
  let F (g : R.zeroGroup) := ENNReal.ofReal (f g)
  let B (j : ℕ) : ℝ := (j : ℝ) + 1
  let c : ℝ := (C * 2 ^ q) ^ 2
  have hc : 0 ≤ c := sq_nonneg _
  have hB (j : ℕ) : 1 ≤ B j := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hB₀ (j : ℕ) : 0 < B j := zero_lt_one.trans_le (hB j)
  -- The lower endpoints of the shells bound the exponential and the weight.
  have hpoint (j l : ℕ) (g : R.zeroGroup) (hg : g ∈ d.cartanLengthShell α j l) :
      f g ≤ c * Real.exp (-2 * (l : ℝ)) * B j ^ ((q : ℝ) * 2 - r) := by
    obtain ⟨H, _, hchamber, hrho, -, u₁, u₂, heq⟩ := hg.1
    let k₁ := R.maximalCompactZeroGroupEquiv.symm u₁
    let k₂ := R.maximalCompactZeroGroupEquiv.symm u₂
    have hgG : (g : G) = (k₁ : G) * R.exp (H : R.lieAlgebra) * (k₂ : G) :=
      congrArg (fun x : R.zeroGroup => (x : G)) heq
    have hσ : R.cartanLength (g : G) = R.cartanLength (R.exp (H : R.lieAlgebra)) := by
      rw [hgG]
      exact R.cartanLength_mul_exp_mul k₁ k₂ ⟨H, d.isMaximalAbelian.prop.1 H.property⟩
    have hξ : sphericalXi d (g : G) = sphericalXi d (R.exp (H : R.lieAlgebra)) := by
      rw [hgG, sphericalXi_mul_compact d _ k₂, sphericalXi_compact_mul d k₁]
    have hp : (1 + R.cartanLength (g : G)) ^ q ≤ 2 ^ q * B j ^ q := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (hbase g).le _ q
      dsimp [B]
      linarith [hg.2.2, Nat.cast_nonneg (α := ℝ) j]
    have hupper : sphericalXi d (g : G) ≤ C * 2 ^ q * Real.exp (-(l : ℝ)) * B j ^ q := by
      calc
        _ ≤ C * Real.exp (-d.rho H) * (1 + R.cartanLength (g : G)) ^ q := by
          rw [hξ, hσ]
          exact hXi H hchamber
        _ ≤ C * Real.exp (-(l : ℝ)) * (2 ^ q * B j ^ q) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hrho)) hC.le)
            hp (pow_nonneg (hbase g).le _) (by positivity)
        _ = _ := by ring
    have hsq : sphericalXi d (g : G) ^ 2 ≤
        c * Real.exp (-2 * (l : ℝ)) * B j ^ ((q : ℝ) * 2) := by
      have he : Real.exp (-(l : ℝ)) ^ 2 = Real.exp (-2 * (l : ℝ)) := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
      have hb : (B j ^ q) ^ 2 = B j ^ ((q : ℝ) * 2) := by
        rw [← pow_mul, ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
      simpa only [mul_pow, he, hb, c] using
        (pow_le_pow_left₀ (sphericalXi_pos d _).le hupper 2)
    have hw : (1 + R.cartanLength (g : G)) ^ (-r) ≤ B j ^ (-r) := by
      apply Real.rpow_le_rpow_of_nonpos (hB₀ j) _ (neg_nonpos.mpr hr₀)
      dsimp [B]
      linarith [hg.2.1]
    calc
      f g ≤ (c * Real.exp (-2 * (l : ℝ)) * B j ^ ((q : ℝ) * 2)) * B j ^ (-r) :=
        mul_le_mul hsq hw (Real.rpow_nonneg (hbase g).le _) (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add (hB₀ j), sub_eq_add_neg]
  -- Squaring the spherical bound cancels the exponential factor in the mass.
  let E (j l : ℕ) := ∫⁻ g in d.cartanLengthShell α j l, F g ∂μ
  have hE (j l : ℕ) : E j l ≤ ENNReal.ofReal (c * V * B j ^ (-3 : ℝ)) := by
    let U := c * Real.exp (-2 * (l : ℝ)) * B j ^ ((q : ℝ) * 2 - r)
    have hU : 0 ≤ U := by dsimp [U]; positivity
    calc
      E j l ≤ ∫⁻ _ in d.cartanLengthShell α j l, ENNReal.ofReal U ∂μ :=
        setLIntegral_mono measurable_const fun g hg => ENNReal.ofReal_le_ofReal (hpoint j l g hg)
      _ = ENNReal.ofReal U * μ (d.cartanLengthShell α j l) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal U * ENNReal.ofReal (V * B j ^ m * Real.exp (2 * (l : ℝ))) := by
        gcongr
        exact hmass j l
      _ = ENNReal.ofReal (c * V * B j ^ ((q : ℝ) * 2 + (m : ℝ) - r)) := by
        rw [← ENNReal.ofReal_mul hU]
        congr 1
        have he : Real.exp (-2 * (l : ℝ)) * Real.exp (2 * (l : ℝ)) = 1 := by
          rw [← Real.exp_add, show -2 * (l : ℝ) + 2 * (l : ℝ) = 0 by ring, Real.exp_zero]
        calc
          _ = c * V * (B j ^ ((q : ℝ) * 2 - r) * B j ^ (m : ℝ)) *
              (Real.exp (-2 * (l : ℝ)) * Real.exp (2 * (l : ℝ))) := by
            rw [Real.rpow_natCast]
            dsimp [U]
            ring
          _ = _ := by
            rw [he, mul_one, ← Real.rpow_add (hB₀ j)]
            rw [show (q : ℝ) * 2 - r + (m : ℝ) = (q : ℝ) * 2 + (m : ℝ) - r by ring]
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hB j) (by linarith))
          (mul_nonneg hc hV))
  -- For a fixed length shell, only linearly many rho shells can occur.
  let J (j : ℕ) : ℕ := ⌊D * B j⌋₊ + 1
  have hJ (j : ℕ) : (J j : ℝ) ≤ (D + 1) * B j := by
    change ((⌊D * B j⌋₊ + 1 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add (Nat.floor_le (mul_nonneg hD (hB₀ j).le)) (hB j)
  let S (j : ℕ) := ⋃ l : ℕ, d.cartanLengthShell α j l
  have hS (j : ℕ) : S j = ⋃ l : Fin (J j), d.cartanLengthShell α j l := by
    ext g
    simp only [S, mem_iUnion]
    constructor
    · rintro ⟨l, hg⟩
      exact ⟨⟨l, Nat.lt_succ_of_le (Nat.le_floor (hfinite j l ⟨g, hg⟩))⟩, hg⟩
    · rintro ⟨l, hg⟩
      exact ⟨l, hg⟩
  let P (j : ℕ) := c * V * (D + 1) * B j ^ (-2 : ℝ)
  have hP₀ (j : ℕ) : 0 ≤ P j := by dsimp [P]; positivity
  have hSIntegral (j : ℕ) : ∫⁻ g in S j, F g ∂μ ≤ ENNReal.ofReal (P j) := by
    rw [hS]
    calc
      _ ≤ ∑' l : Fin (J j), E j l := lintegral_iUnion_le _ _
      _ ≤ ∑' _ : Fin (J j), ENNReal.ofReal (c * V * B j ^ (-3 : ℝ)) :=
        ENNReal.tsum_le_tsum fun l => hE j l
      _ = ENNReal.ofReal ((J j : ℝ) * (c * V * B j ^ (-3 : ℝ))) := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (((D + 1) * B j) * (c * V * B j ^ (-3 : ℝ))) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hJ j) (by positivity))
      _ = _ := by
        have hp : B j * B j ^ (-3 : ℝ) = B j ^ (-2 : ℝ) := by
          nth_rw 1 [← Real.rpow_one (B j)]
          rw [← Real.rpow_add (hB₀ j)]
          norm_num
        congr 1
        dsimp [P]
        rw [← hp]
        ring
  have hsum : Summable P := by
    have hp : (-2 : ℝ) < -1 := by norm_num
    have h := ((summable_nat_add_iff 1).2 (Real.summable_nat_rpow.mpr hp)).mul_left
      (c * V * (D + 1))
    simpa only [P, B, Nat.cast_add, Nat.cast_one] using h
  calc
    ∫⁻ g, F g ∂μ = ∫⁻ g in ⋃ j, S j, F g ∂μ := by
      rw [show (⋃ j, S j) = univ from hcover, Measure.restrict_univ]
    _ ≤ ∑' j, ∫⁻ g in S j, F g ∂μ := lintegral_iUnion_le _ _
    _ ≤ ∑' j, ENNReal.ofReal (P j) := ENNReal.tsum_le_tsum hSIntegral
    _ = ENNReal.ofReal (∑' j, P j) := (ENNReal.ofReal_tsum_of_nonneg hP₀ hsum).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- The square of the elementary spherical function is integrable against every
sufficiently large inverse power of one plus Cartan length. -/
theorem xiSquareWeightIntegrable : XiSquareWeightIntegrableStatement R := by
  intro dI μ hμ
  obtain ⟨n, b, α, hpos, hroot, hrho⟩ := dI.positiveRootBasis
  exact integrable_of_chamber_and_shells dI b α μ hpos hroot hrho hμ
    dI.sphericalXiChamberPolynomialBound dI.cartanLengthShellVolume

end Langlands.RealReductive.RealReductiveGroup
