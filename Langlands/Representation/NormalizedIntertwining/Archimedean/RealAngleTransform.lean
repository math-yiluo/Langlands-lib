import Langlands.Representation.NormalizedIntertwining.Archimedean.RealRankOneParity
import Langlands.Representation.Archimedean.RealBlockFrobeniusMap

/-!
# Fourier coefficients of the real rank-one angle transform

In the convergence half-plane, the angle transform acts diagonally on
trigonometric polynomials. The eigenvalues are the rank-one mode integrals.
-/

noncomputable section

open MeasureTheory Set
open scoped Manifold ContDiff Matrix.Norms.Operator
open Langlands.Archimedean.RealBlockFourierFinite
open Langlands.Archimedean.RealBlockMultiplier

namespace Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier

/-- The real rank-one angle kernel applied to translates of a function of one angle. -/
def angleTransform (u : ℂ) (F : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ θ in Ioo 0 Real.pi, (Real.sin θ : ℂ) ^ (u - 1) * F (θ + t)

private theorem expMode_add_angles (k : ℤ) (θ t : ℝ) :
    expMode k (θ + t) = expMode k θ * expMode k t := by
  simp only [expMode, Complex.ofReal_add, ← Complex.exp_add]
  congr 1
  ring

/-- The angle kernels applied to a trigonometric polynomial are integrable. The
transform preserves the degree bound and acts on each coefficient by its mode integral. -/
theorem angleTransform_trigPoly {u : ℂ} (hu : 0 < u.re) {D : ℕ} {F : ℝ → ℂ}
    (hF : F ∈ trigPoly D) :
    (∀ t, IntegrableOn (fun θ => (Real.sin θ : ℂ) ^ (u - 1) * F (θ + t)) (Ioo 0 Real.pi)) ∧
      angleTransform u F ∈ trigPoly D ∧
      ∀ k, coeff k (angleTransform u F) = modeIntegral k u * coeff k F := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨j, hj, rfl⟩ := hF
    obtain ⟨_, _, hi⟩ := exists_differentiable_modeIntegral j
    have hmode (t : ℝ) : (fun θ => (Real.sin θ : ℂ) ^ (u - 1) * expMode j (θ + t)) =
        fun θ => modeIntegrand j u θ * expMode j t := by
      funext θ
      rw [expMode_add_angles, modeIntegrand, mul_assoc]
    have hT : angleTransform u (expMode j) = modeIntegral j u • expMode j := by
      funext t
      simp only [angleTransform, hmode, integral_mul_const, modeIntegral, Pi.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_, ?_⟩
    · intro t
      rw [hmode t]
      exact (hi u hu).1.mul_const _
    · rw [hT]
      exact (trigPoly D).smul_mem _ (expMode_mem_trigPoly hj)
    · intro k
      rw [hT, coeff_smul, coeff_expMode]
      split_ifs with h
      · subst k
        rfl
      · simp
  | zero =>
    have hzero : angleTransform u 0 = 0 := by
      funext t
      simp [angleTransform]
    refine ⟨fun t => ?_, hzero.symm ▸ (trigPoly D).zero_mem, fun k => ?_⟩
    · simp
    · simp [hzero, coeff_zero_fun]
  | add F G hF hG hTF hTG =>
    have hsum : angleTransform u (F + G) = angleTransform u F + angleTransform u G := by
      funext t
      simp only [angleTransform, Pi.add_apply, mul_add]
      exact integral_add (hTF.1 t) (hTG.1 t)
    refine ⟨fun t => ?_, hsum.symm ▸ (trigPoly D).add_mem hTF.2.1 hTG.2.1, fun k => ?_⟩
    · have hkernel : (fun θ => (Real.sin θ : ℂ) ^ (u - 1) * (F + G) (θ + t)) =
          ((fun θ => (Real.sin θ : ℂ) ^ (u - 1) * F (θ + t)) +
            fun θ => (Real.sin θ : ℂ) ^ (u - 1) * G (θ + t)) := by
        funext θ
        simp only [Pi.add_apply, mul_add]
      rw [hkernel]
      exact (hTF.1 t).add (hTG.1 t)
    · rw [hsum, coeff_add (continuous_of_mem_trigPoly hTF.2.1)
        (continuous_of_mem_trigPoly hTG.2.1), hTF.2.2, hTG.2.2,
        coeff_add (continuous_of_mem_trigPoly hF) (continuous_of_mem_trigPoly hG), mul_add]
  | smul c F _ hTF =>
    have hscale (t : ℝ) : (fun θ => (Real.sin θ : ℂ) ^ (u - 1) * (c • F) (θ + t)) =
        fun θ => c * ((Real.sin θ : ℂ) ^ (u - 1) * F (θ + t)) := by
      funext θ
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have hT : angleTransform u (c • F) = c • angleTransform u F := by
      funext t
      unfold angleTransform
      rw [hscale, integral_const_mul]
      rfl
    refine ⟨fun t => ?_, hT.symm ▸ (trigPoly D).smul_mem c hTF.2.1, fun k => ?_⟩
    · rw [hscale]
      exact (hTF.1 t).const_mul c
    · rw [hT, coeff_smul, hTF.2.2, coeff_smul]
      ring

/-- The coefficient of the angle transform on a fixed parity class is the
generic multiplier times the real Gamma quotient of the lowest mode of that parity. -/
theorem coeff_angleTransform_eq_genericMultiplier {u : ℂ} (hu : 0 < u.re)
    {D : ℕ} {F : ℝ → ℂ} (hF : F ∈ trigPoly D)
    {ε : ℕ} (hε : ε < 2) {k : ℤ} (hk : Even (k - ε)) :
    coeff k (angleTransform u F) =
      (Complex.I ^ ε * (Complex.Gammaℝ (u + (ε : ℂ)) / Complex.Gammaℝ (u + (ε : ℂ) + 1))) *
        (genericMultiplier u (ε : ℤ) k * coeff k F) := by
  rw [(angleTransform_trigPoly hu hF).2.2,
    modeIntegral_eq_gammaReal_mul_genericMultiplier hu hε hk, mul_assoc]

/-- A trigonometric polynomial with the transformed coefficients is the
angle transform. -/
theorem eq_angleTransform_of_coeff_eq {u : ℂ} (hu : 0 < u.re)
    {D E : ℕ} {F G : ℝ → ℂ} (hF : F ∈ trigPoly D) (hG : G ∈ trigPoly E)
    (h : ∀ k, coeff k G = modeIntegral k u * coeff k F) :
    G = angleTransform u F := by
  have hA := angleTransform_trigPoly hu hF
  have hG' := trigPoly_mono (le_max_right D E) hG
  have hA' := trigPoly_mono (le_max_left D E) hA.2.1
  funext t
  rw [eq_sum_coeff_of_mem_trigPoly hG', eq_sum_coeff_of_mem_trigPoly hA']
  simp only [h, hA.2.2]

open Langlands.Archimedean Langlands.LocalFactor.Archimedean
open RealBlockRotation RealBlockFrobeniusMap RealBlockJacquet

set_option backward.isDefEq.respectTransparency false in
/-- On compact rotation orbits, the Frobenius map with the generic multiplier
gives the real angle transform after multiplication by the scalar of the
lowest mode. -/
theorem angleTransform_rotation_eq_blockFrobMap {n p : ℕ} {ds es : List RealBlock}
    {u : ℂ} (hu : 0 < u.re) {ε : ℕ} (hε : ε < 2) {σ : ℂ}
    (h : IsBlockFrobData n ds es p (ε : ℤ) σ (genericMultiplier u (ε : ℤ)))
    (f : kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n))
    {g : Langlands.GeneralLinear n ℝ} (hg : g ∈ unitaryCompact ℝ n) :
    angleTransform u (fun θ => f.val (blockRotation n p θ * g)) =
      (Complex.I ^ ε * (Complex.Gammaℝ (u + (ε : ℂ)) / Complex.Gammaℝ (u + (ε : ℂ) + 1))) •
        (fun θ => (blockFrobMap h f).val (blockRotation n p θ * g)) := by
  let c := Complex.I ^ ε *
    (Complex.Gammaℝ (u + (ε : ℂ)) / Complex.Gammaℝ (u + (ε : ℂ) + 1))
  let A := blockFrobMap h f
  let F (θ : ℝ) := f.val (blockRotation n p θ * g)
  let G (θ : ℝ) := A.val (blockRotation n p θ * g)
  obtain ⟨D, hD⟩ := exists_trigPoly_of_mem_kFiniteVectors h.lt
    (contMDiff_of_mem_realStandardModule f.2.1).continuous f.2.2
  obtain ⟨E, hE⟩ := exists_trigPoly_of_mem_kFiniteVectors h.lt
    (contMDiff_of_mem_realStandardModule A.2.1).continuous A.2.2
  change angleTransform u F = c • G
  symm
  apply eq_angleTransform_of_coeff_eq hu (hD g hg) ((trigPoly E).smul_mem c (hE g hg))
  intro j
  have hK : coeff j G = genericMultiplier u (ε : ℤ) j * coeff j F :=
    blockFourierCoefficient_blockFrobMap h f hg j
  rw [coeff_smul, hK]
  by_cases hj : Even (j - (ε : ℤ))
  · rw [modeIntegral_eq_gammaReal_mul_genericMultiplier hu hε hj]
    exact (mul_assoc _ _ _).symm
  · have hf : coeff j F = 0 := blockFourierCoefficient_eq_zero_of_not_even h.lt h.par f hj g
    rw [hf]
    simp only [mul_zero]

end Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier
