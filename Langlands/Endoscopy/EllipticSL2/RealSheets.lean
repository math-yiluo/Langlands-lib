import Langlands.Endoscopy.EllipticSL2.SymmetricSlope
import Langlands.Analysis.DistributionFamilyIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # The signed real elliptic integral over two sheets -/

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace Langlands.Endoscopy.EllipticSL2

/-- A jointly smooth kernel supported in a fixed compact set of integration variables
is a smooth compact family. The derivatives in the second variable are restrictions
of the joint derivatives along the linear inclusion of the second summand. -/
theorem smoothCompactFamily_of_kernel {X A : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {F : X → A → ℂ} (hF : ContDiff ℝ ∞ (fun p : X × A => F p.1 p.2))
    {K : Set X} (hc : IsCompact K) (h0 : ∀ y ∉ K, ∀ z, F y z = 0) :
    Langlands.Analysis.SmoothCompactFamily F := by
  refine ⟨fun y => hF.comp (contDiff_const.prodMk contDiff_id), fun i => ?_, ⟨K, hc, h0⟩⟩
  let j := ContinuousLinearMap.inr ℝ X A
  let L : (X × A [×i]→L[ℝ] ℂ) →L[ℝ] (A [×i]→L[ℝ] ℂ) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => j)
  let G := fun p : X × A => F p.1 p.2
  have he (p : X × A) : iteratedFDeriv ℝ i (F p.1) p.2 = L (iteratedFDeriv ℝ i G p) := by
    let g := fun u => G ((p.1, 0) + u)
    have hg : ContDiff ℝ ∞ g := hF.comp (contDiff_const.add contDiff_id)
    have h : F p.1 = g ∘ j := by ext; simp [g, G, j]
    rw [h, j.iteratedFDeriv_comp_right hg _ (by simp),
      show iteratedFDeriv ℝ i g (j p.2) = iteratedFDeriv ℝ i G ((p.1, 0) + j p.2) from
        iteratedFDeriv_comp_add_left (f := G) i (p.1, 0) (j p.2)]
    simp [j, L]
  simp only [he]
  exact L.continuous.comp (hF.continuous_iteratedFDeriv (m := i) (by simp))

namespace RealSheets

/-- The matrix has rows `(a+x,v+w)` and `(v-w,a-x)`.
At determinant `a²-d b²` the square of `w` is this polynomial. -/
def radicand (d : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  p.2.1 ^ 2 + p.2.2 ^ 2 - d * p.1.2 ^ 2

/-- Tests have coordinates `((a,w),(x,v))`. The variable `b` enters only through
`radicand`, leaving the integration variables `(x,v)` unchanged. -/
def lift (f : (ℝ × ℝ) × (ℝ × ℝ) → ℂ) (p : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) : ℂ :=
  f ((p.1.1.1, p.2), p.1.2)

/-- Signed density, extended over the vertex by the symmetric slope. -/
def density (d : ℝ) (f : (ℝ × ℝ) × (ℝ × ℝ) → ℂ) (z y : ℝ × ℝ) : ℂ :=
  symmetricSlope (radicand d) (lift f) (z,y)

/-- Integration over the common `(x,v)` plane. -/
def integral (d : ℝ) (f : (ℝ × ℝ) × (ℝ × ℝ) → ℂ) (z : ℝ × ℝ) : ℂ :=
  ∫ y, density d f z y

variable {f : (ℝ × ℝ) × (ℝ × ℝ) → ℂ} {d : ℝ}

theorem lift_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (lift f) :=
  hf.comp (by fun_prop : ContDiff ℝ ∞ (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ =>
    ((p.1.1.1, p.2), p.1.2)))

theorem radicand_nonneg (hd : d ≤ 0) (p : (ℝ × ℝ) × (ℝ × ℝ)) : 0 ≤ radicand d p :=
  sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hd (sq_nonneg _)).trans
    (add_nonneg (sq_nonneg _) (sq_nonneg _)))

theorem radicand_pos (hd : d < 0) {z : ℝ × ℝ} (hb : z.2 ≠ 0) (y : ℝ × ℝ) :
    0 < radicand d (z,y) :=
  sub_pos.mpr ((mul_neg_of_neg_of_pos hd (sq_pos_of_ne_zero hb)).trans_le
    (add_nonneg (sq_nonneg _) (sq_nonneg _)))

theorem density_smooth (hd : d ≤ 0) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × (ℝ × ℝ) => density d f p.1 p.2) :=
  symmetricSlope_smooth (lift_smooth hf) (by unfold radicand; fun_prop) (radicand_nonneg hd)

theorem density_zero (hf : ContDiff ℝ ∞ f) {y : ℝ × ℝ} (hy : y ∉ Prod.snd '' tsupport f)
    (z : ℝ × ℝ) : density d f z y = 0 := by
  apply symmetricSlope_eq_zero (lift_smooth hf)
  intro t
  change f ((z.1,t),y) = 0
  exact image_eq_zero_of_notMem_tsupport (fun h => hy ⟨((z.1,t),y), h, rfl⟩)

theorem density_integrable (hd : d ≤ 0) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (z : ℝ × ℝ) : Integrable (density d f z) := by
  have h : Continuous (density d f z) :=
    (density_smooth hd hf).continuous.comp (continuous_const.prodMk continuous_id)
  apply h.integrable_of_hasCompactSupport
  exact HasCompactSupport.of_support_subset_isCompact (hc.image continuous_snd)
    (fun y hy => by_contra fun h' => hy (density_zero hf h' z))

theorem integral_smooth (hd : d ≤ 0) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (integral d f) := by
  apply Langlands.Analysis.contDiff_integral_family (Φ := fun y z => density d f z y)
  apply smoothCompactFamily_of_kernel _ (hc.image continuous_snd) (fun _ hy => density_zero hf hy)
  exact (density_smooth hd hf).comp (contDiff_snd.prodMk contDiff_fst)

theorem smul_density (hf : ContDiff ℝ ∞ f) (d : ℝ) (z y : ℝ × ℝ) :
    √(radicand d (z,y)) • density d f z y =
      f ((z.1,√(radicand d (z,y))),y) - f ((z.1,-√(radicand d (z,y))),y) :=
  smul_symmetricSlope (lift_smooth hf) _ _

theorem density_regular (hf : ContDiff ℝ ∞ f) (hd : d < 0) {z : ℝ × ℝ}
    (hb : z.2 ≠ 0) (y : ℝ × ℝ) :
    density d f z y = (√(radicand d (z,y)))⁻¹ •
      (f ((z.1,√(radicand d (z,y))),y) - f ((z.1,-√(radicand d (z,y))),y)) := by
  rw [← smul_density hf, inv_smul_smul₀ (Real.sqrt_pos.mpr (radicand_pos hd hb y)).ne']

/-- The two ordinary densities correspond to `ε = 1` and `ε = -1`. -/
def sheet (d ε : ℝ) (f : (ℝ × ℝ) × (ℝ × ℝ) → ℂ) (z y : ℝ × ℝ) : ℂ :=
  (√(radicand d (z,y)))⁻¹ • f ((z.1,ε * √(radicand d (z,y))),y)

theorem sheet_integrable (hf : Continuous f) (hc : HasCompactSupport f) (hd : d < 0)
    {z : ℝ × ℝ} (hb : z.2 ≠ 0) (ε : ℝ) : Integrable (sheet d ε f z) := by
  have hr : Continuous (fun y => √(radicand d (z,y))) := by unfold radicand; fun_prop
  have h : Continuous (sheet d ε f z) :=
    (hr.inv₀ fun y => (Real.sqrt_pos.mpr (radicand_pos hd hb y)).ne').smul
      (hf.comp ((continuous_const.prodMk (continuous_const.mul hr)).prodMk continuous_id))
  apply h.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (hc.image continuous_snd)
  intro y hy
  by_contra h'
  apply hy
  unfold sheet
  rw [image_eq_zero_of_notMem_tsupport (f := f) (fun h => h' ⟨_, h, rfl⟩), smul_zero]

theorem integral_regular (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hd : d < 0) {z : ℝ × ℝ} (hb : z.2 ≠ 0) :
    integral d f z = (∫ y, sheet d 1 f z y) - ∫ y, sheet d (-1) f z y := by
  rw [← integral_sub (sheet_integrable hf.continuous hc hd hb 1)
    (sheet_integrable hf.continuous hc hd hb (-1))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    simp only [density_regular hf hd hb, sheet, one_mul, neg_mul, smul_sub]

end RealSheets
end Langlands.Endoscopy.EllipticSL2
