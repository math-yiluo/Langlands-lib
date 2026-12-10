import Langlands.Analysis.Meromorphic.CompactJetIntegralPointNormalization
import Langlands.Covering.KazhdanPatterson.KPBanachComplexPolarNormalization
import Langlands.Covering.KazhdanPatterson.KPComplexDiskAngleChart
import Langlands.Representation.NormalizedIntertwining.Archimedean.RankOneJetIntegralContinuations

/-! # The complex simple integral with a varying right argument -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Set Metric MeasureTheory TopologicalSpace
open Langlands.Analysis Langlands.Archimedean Langlands.GeneralLinear Langlands.TruncatedMellin
open Langlands.LocalFactor.Archimedean
open Langlands.Archimedean.ComplexSwapJacquet (chart)
open Langlands.NormalizedIntertwining.Archimedean.ComplexRankOne
open scoped Classical ContDiff Manifold Matrix.Norms.Operator

local notation "Jet" => compactTestJetSpace (F := ℂ)

private def jetAngle (a : ℝ × ℝ) : ℝ × ℝ := (Real.arcsin a.1, a.2)

private theorem continuous_jetAngle : Continuous jetAngle :=
  (Real.continuous_arcsin.comp continuous_fst).prodMk continuous_snd

private theorem contDiffOn_jetAngle :
    ContDiffOn ℝ 2 jetAngle (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
  refine (Real.contDiffOn_arcsin.comp contDiff_fst.contDiffOn ?_).prodMk contDiff_snd.contDiffOn
  intro a ha
  change a.1 ∉ ({-1, 1} : Set ℝ)
  simp only [mem_insert_iff, mem_singleton_iff, not_or]
  exact ⟨ha.1.1.ne', ha.1.2.ne⟩

private theorem complexPolarRadius_mem (x : ℂ) : complexPolarRadius ‖x‖ ∈ Icc (0 : ℝ) 1 := by
  refine ⟨inv_nonneg.mpr (Real.sqrt_nonneg _), inv_le_one_of_one_le₀ ?_⟩
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  nlinarith [sq_nonneg ‖x‖]

private theorem polarMellinWeight_eq (u x : ℂ) :
    polarMellinWeight u x = (complexPolarRadius ‖x‖ : ℂ) ^ (2 * u + 2) := by
  have hr : 0 < Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [polarMellinWeight, ← Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖x‖ ^ 2),
    SimpleFiber.sq_cpow hr, complexPolarRadius, Complex.ofReal_inv,
    Complex.inv_cpow_ofReal_nonneg hr.le, ← Complex.cpow_neg]
  congr 1
  ring

private theorem exists_complexKernelNormalization (n : ℕ) (d : ℤ)
    {A : ℂ → ℂ} (hA : ContinuousOn A (closedBall 0 1))
    (hA₂ : ContDiffOn ℝ 2 A (closedBall 0 (1 / 2))) :
    ∃ R : ℂ → ℂ, DifferentiableOn ℂ R {u | -1 < u.re} ∧
      ∀ u : ℂ, 0 < u.re →
        R u = gammaComplex.denominator ((n : ℂ) * (u + (d.natAbs : ℂ) / 2)) *
          ∫ x, complexPolarKernel d A u x := by
  have hℝ : (NormedSpace.complexToReal : NormedSpace ℝ ℂ) =
      (inferInstance : NormedSpace ℝ ℂ) := by
    apply NormedSpace.ext
    funext r x
    exact IsScalarTower.algebraMap_smul ℂ r x
  obtain ⟨R, hR, hval⟩ := kpBanachComplexPolarNormalization_spec (E := ℂ)
    n d A hA (by rw [hℝ]; exact hA₂)
  refine ⟨R, hR, fun u hu => ?_⟩
  have heq := (kpComplexPolarCoordinates d A hA u hu).2
  have h := hval u hu
  change R u = _ * mellin ((Ioc 0 1).indicator (complexAngularAverage d A)) (2 * u) at h
  rw [← heq] at h
  exact h

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- In the split complex simple chart, the reciprocal-gamma-normalized operator on
nested jets gives the integral at each right point when the input records the
weighted angular evaluations of a principal-series section there. -/
def KPComplexRightJetNormalizationStatement : Prop :=
  ∀ (n r : ℕ) (k : Fin r → ℤ) {i j : Fin r} (hij : j.val = i.val + 1)
    (Ka : Compacts (ℝ × ℝ)) (Kx : Compacts X) (qa qx : ℕ), 2 < qa →
    let d := k j - k i
    let γ (u : ℂ) := gammaComplex.denominator ((n : ℂ) * (u + (d.natAbs : ℂ) / 2))
    ∃ B : ℂ → compactTestJetSpace (F := Jet Kx qx) Ka qa →L[ℂ] Jet Kx qx,
      DifferentiableOn ℂ B {u | -1 < u.re} ∧
      ∀ (s : Fin r → ℂ) (F : X → GeneralLinear r ℂ → ℂ),
        (∀ y, F y ∈ principalSeries ℂ r (kpComplexCharacterFamily k s)) →
        ∀ (J : compactTestJetSpace (F := Jet Kx qx) Ka qa),
          (∀ a ∈ Icc 0 (Real.pi / 2) ×ˢ Icc (-Real.pi) Real.pi, ∀ y,
            nestedCompactTestJetEval (F := ℂ) Ka Kx qa qx (a, y) J =
              (-1 : ℂ) ^ (k i) * polarPhase d a.2 *
                F y (ComplexBlock.block i.val (by omega) (complexDiskAngleCompact a))) →
          0 < (s i - s j).re → ∀ y,
            compactTestJetEval Kx qx y (B (s i - s j) J) =
              γ (s i - s j) * ∫ t : ℂ, F y (chart i j hij t)

set_option maxHeartbeats 4500000 in
theorem kpComplexRightJetNormalization : KPComplexRightJetNormalizationStatement (X := X) := by
  intro n r k i j hij Ka Kx qa qx hq d γ
  have hblock : i.val + 2 ≤ r := by omega
  let H : Set ℂ := {u | -1 < u.re}
  let C : Set ℂ := {u | 0 < u.re}
  let P : Finset ℂ := {0, -(1 / 2)}
  let point := jetAngle ∘ polarMellinCoordinates
  have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hHC : IsPreconnected H :=
    (convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear (-1 : ℝ)).isPreconnected
  have hC : IsOpen C := isOpen_lt continuous_const Complex.continuous_re
  have hγ : Differentiable ℂ γ :=
    gammaComplex.entire.comp ((differentiable_id.add_const ((d.natAbs : ℂ) / 2)).const_mul (n : ℂ))
  have hd (u : ℂ) : denominator (1 + 1) (2 * u) = 4 * ∏ a ∈ P, (u - a) := by
    simp [P, denominator, Fin.prod_univ_two, Finset.prod_insert]
    ring
  have hstrip : {u : ℂ | -((1 + 1 : ℕ) : ℝ) < (2 * u).re} = H := by
    ext u
    norm_num [H, Complex.mul_re]
    constructor <;> intro h <;> linarith
  have hT : HasCompactJetIntegralContinuation (Jet Kx qx) Ka qa volume point polarMellinWeight
      (fun u => 4 * ∏ a ∈ P, (u - a)) H C := by
    simpa only [hd, hstrip] using
      hasCompactJetIntegralContinuation_polar (F := Jet Kx qx) Ka qa 1 hq
        continuous_jetAngle contDiffOn_jetAngle
  have hP (a : ℂ) (ha : a ∈ P) : a ∈ H := by
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> norm_num [H, Complex.div_re]
  have hCP (u : ℂ) (hu : u ∈ C) : u ∉ P := by
    intro hp
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num [C, Complex.div_re] at hu
  obtain ⟨B, hB, hInt, hVal⟩ := hT.normalize_of_point_evaluations P (by norm_num) hH hHC
    (by norm_num [H] : (1 : ℂ) ∈ H) (hC.mem_nhds (by norm_num [C] : (1 : ℂ) ∈ C))
    hP (fun u hu => lt_trans (by norm_num : (-1 : ℝ) < 0) hu) hCP hγ.differentiableOn
  refine ⟨B, hB, fun s F hF J hJ hs y => ?_⟩
  let A (y : X) (p : ℂ) :=
    (-1 : ℂ) ^ (k i) * complexPolarAmplitude i.val hblock (F y) 1 p
  have hpoint (y : X) (u t : ℂ) :
      polarMellinWeight u t * nestedCompactTestJetEval (F := ℂ) Ka Kx qa qx (point t, y) J =
        complexPolarKernel d (A y) u t := by
    let ρ := complexPolarRadius ‖t‖
    have hρ : ρ ∈ Icc (0 : ℝ) 1 := complexPolarRadius_mem t
    have ht : point t ∈ Icc 0 (Real.pi / 2) ×ˢ Icc (-Real.pi) Real.pi :=
      ⟨⟨Real.arcsin_nonneg.mpr hρ.1, Real.arcsin_le_pi_div_two _⟩,
        (Complex.neg_pi_lt_arg t).le, Complex.arg_le_pi t⟩
    rw [hJ _ ht, polarMellinWeight_eq]
    change (ρ : ℂ) ^ (2 * u + 2) *
      ((-1 : ℂ) ^ (k i) * polarPhase d (Complex.arg t) *
        F y (ComplexBlock.block i.val hblock (complexDiskAngleCompact (Real.arcsin ρ,
          Complex.arg t)))) = complexPolarKernel d (A y) u t
    rw [kpComplexDiskAngleChart.2 ρ ⟨by linarith [hρ.1], hρ.2⟩]
    simp only [complexPolarKernel, A, complexPolarAmplitude, mul_one]
    ring
  have htests (y : X) :
      ∃ R : ℂ → ℂ, DifferentiableOn ℂ R H ∧ ∀ u ∈ C,
        R u = γ u * ∫ t : ℂ,
          polarMellinWeight u t * nestedCompactTestJetEval (F := ℂ) Ka Kx qa qx (point t, y) J := by
    obtain ⟨hcont, hdiff⟩ := complexPolarAmplitude_regularity i.val hblock (f := F y) (hF y).1 1
    have hAd : ContDiffOn ℝ 2 (A y) (closedBall 0 (1 / 2)) := by
      exact hdiff.const_smul ((-1 : ℂ) ^ (k i))
    have hAc : ContinuousOn (A y) (closedBall 0 1) :=
      (hcont.const_mul ((-1 : ℂ) ^ (k i))).continuousOn
    have hExists := @exists_complexKernelNormalization n d (A y) hAc hAd
    obtain ⟨R, hR, hval⟩ := hExists
    refine ⟨R, hR, fun u hu => ?_⟩
    simp_rw [hpoint]
    exact hval u hu
  rw [hVal J htests (s i - s j) hs, compactTestJetEval_smul_integral Kx qx y (hInt _ hs J)]
  apply congrArg (γ (s i - s j) * ·)
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  simp only [map_smul, smul_eq_mul]
  change polarMellinWeight (s i - s j) t *
    nestedCompactTestJetEval (F := ℂ) Ka Kx qa qx (point t, y) J = _
  rw [hpoint, ← mul_one (chart i j hij t), kpComplexSimplePolar_eval (hF y) hij 1 t]
  simp only [complexPolarKernel, A]
  ring

end Langlands.KazhdanPatterson
