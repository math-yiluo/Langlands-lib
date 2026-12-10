import Langlands.Representation.RealReductive.UnitaryLieVandermondeDifferential

/-!
# Vandermonde weighting of the quadratic radial expression

The harmonic linear Vandermonde converts the first-order root drift
into the cross term of the angle Laplacian's product rule.
-/

open Filter Function Langlands.Shimura MeasureTheory MeasureTheory.Measure Topology
open scoped BigOperators Classical ContDiff Matrix.Norms.Operator

namespace Langlands.RealReductive

noncomputable section

section ProductRule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem iteratedFDeriv_two_diag_eq_fderiv {f : E → ℂ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (v : E) :
    iteratedFDeriv ℝ 2 f x (fun _ => v) =
      fderiv ℝ (fun y => fderiv ℝ f y v) x v := by
  have hd := hf.differentiableAt_iteratedFDeriv (by norm_num : (1 : ℕ∞ω) < ∞)
  have h := hd.iteratedFDeriv_succ_apply_left' (m := fun _ => v)
  simp only [Fin.tail, iteratedFDeriv_one_apply] at h
  exact h

private theorem iteratedFDeriv_two_mul_diag {f g : E → ℂ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (v : E) :
    iteratedFDeriv ℝ 2 (fun y => f y * g y) x (fun _ => v) =
      iteratedFDeriv ℝ 2 f x (fun _ => v) * g x + f x * iteratedFDeriv ℝ 2 g x (fun _ => v) +
        2 * fderiv ℝ f x v * fderiv ℝ g x v := by
  let df (y : E) := fderiv ℝ f y v
  let dg (y : E) := fderiv ℝ g y v
  have hf₁ := hf.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)
  have hg₁ := hg.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)
  have hdf : DifferentiableAt ℝ df x :=
    ((hf.fderiv_right (m := 1) (by simp)).differentiableAt_one).clm_apply (differentiableAt_const v)
  have hdg : DifferentiableAt ℝ dg x :=
    ((hg.fderiv_right (m := 1) (by simp)).differentiableAt_one).clm_apply (differentiableAt_const v)
  have he : (fun y => fderiv ℝ (fun z => f z * g z) y v) =ᶠ[𝓝 x]
      fun y => df y * g y + f y * dg y := by
    filter_upwards [hf₁.eventually (by simp), hg₁.eventually (by simp)] with y hfy hgy
    change fderiv ℝ (f * g) y v = _
    rw [((hfy.differentiableAt_one.hasFDerivAt).mul hgy.differentiableAt_one.hasFDerivAt).fderiv]
    simp only [df, dg, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  have hprod :=
    ((hdf.hasFDerivAt.mul hg₁.differentiableAt_one.hasFDerivAt).add
      (hf₁.differentiableAt_one.hasFDerivAt.mul hdg.hasFDerivAt)).fderiv
  rw [iteratedFDeriv_two_diag_eq_fderiv (hf.mul hg), he.fderiv_eq]
  change fderiv ℝ (df * g + f * dg) x v = _
  rw [hprod,
    iteratedFDeriv_two_diag_eq_fderiv hf, iteratedFDeriv_two_diag_eq_fderiv hg]
  simp only [df, dg, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

end ProductRule

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Angles" => TorusAngles ι n
local notation "Roots" => ι × Fin n × Fin n

/-- The angular Lie orbital integral multiplied by the linear Vandermonde. -/
def unitaryWeightedLieOrbital (μ : Measure G) (F : A → ℂ) (θ : Angles) : ℂ :=
  unitaryLieVandermonde θ * unitaryLieTorusOrbitGroupIntegral μ F θ

private theorem unitaryAngleLaplacian_mul {f g : Angles → ℂ} {θ : Angles}
    (hf : ContDiffAt ℝ ∞ f θ) (hg : ContDiffAt ℝ ∞ g θ) :
    unitaryAngleLaplacian (fun y => f y * g y) θ =
      unitaryAngleLaplacian f θ * g θ + f θ * unitaryAngleLaplacian g θ +
        ∑ k : ι × Fin n, 2 * fderiv ℝ f θ (Pi.single k 1) * fderiv ℝ g θ (Pi.single k 1) := by
  simp only [unitaryAngleLaplacian]
  simp_rw [iteratedFDeriv_two_mul_diag hf hg, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]

private theorem contDiff_lieVandermonde :
    ContDiff ℝ ∞ (unitaryLieVandermonde (ι := ι) (n := n)) := by
  unfold unitaryLieVandermonde
  refine contDiff_prod fun i _ => contDiff_prod fun a _ => contDiff_prod fun b _ => ?_
  by_cases hab : a < b
  · simp only [hab, ite_true]
    exact (Complex.ofRealCLM.contDiff.comp
      ((contDiff_apply ℝ _ (i, a)).sub (contDiff_apply ℝ _ (i, b)))).mul contDiff_const
  · simp only [hab, ite_false]
    exact contDiff_const

private theorem sum_basis_gap_smul_rootDirection (r : Roots) :
    (∑ k : ι × Fin n, ((Pi.single k 1 : Angles) (r.1, r.2.1) - (Pi.single k 1 : Angles) (r.1, r.2.2)) •
      (Pi.single k 1 : Angles)) = rootDirection ι n r := by
  have h (a : ι × Fin n) : (∑ k : ι × Fin n, (Pi.single k 1 : Angles) a • (Pi.single k 1 : Angles)) =
      Pi.single a 1 := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hka
      rw [Pi.single_eq_of_ne hka.symm, zero_smul]
    · simp
  simp only [sub_smul, Finset.sum_sub_distrib, h, rootDirection]

private theorem unitaryLieVandermonde_cross_term (Φ : Angles → ℂ) (θ : Angles)
    (hθ : ∀ i, Injective fun k => θ (i, k)) :
    (∑ k : ι × Fin n,
      2 * fderiv ℝ unitaryLieVandermonde θ (Pi.single k 1) * fderiv ℝ Φ θ (Pi.single k 1)) =
      unitaryLieVandermonde θ * ∑ r ∈ collisionRoots ι n (0 : Angles),
        (2 / (θ (r.1, r.2.1) - θ (r.1, r.2.2))) • fderiv ℝ Φ θ (rootDirection ι n r) := by
  let R := collisionRoots ι n (0 : Angles)
  let V := unitaryLieVandermonde θ
  let D := fderiv ℝ Φ θ
  let e (k : ι × Fin n) : Angles := Pi.single k 1
  let gap (r : Roots) (x : Angles) := x (r.1, r.2.1) - x (r.1, r.2.2)
  calc
    _ = ∑ k : ι × Fin n, ∑ r ∈ R, 2 * ((gap r (e k) / gap r θ) • V) * D (e k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [fderiv_unitaryLieVandermonde_apply θ (e k) hθ, Finset.mul_sum, Finset.sum_mul]
    _ = ∑ r ∈ R, ∑ k : ι × Fin n, V * (2 / gap r θ) • (gap r (e k) • D (e k)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => ?_
      simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.mul_sum, ← Finset.smul_sum]
      have hv : (∑ k : ι × Fin n, gap r (e k) • D (e k)) =
          D (rootDirection ι n r) := by
        simp only [← map_smul, ← _root_.map_sum]
        exact congrArg D (sum_basis_gap_smul_rootDirection r)
      rw [hv]

/-- Multiplication by the Vandermonde intertwines the ambient quadratic
expression on invariant functions and the angle Laplacian on the regular set. -/
theorem unitaryAngleLaplacian_weightedInvariant
    {f : A → ℂ} (hinv : ∀ (g : G) X, f (unitaryLieMatrixConjugation g X) = f X)
    (θ : Angles) (hθ : ∀ i, Injective fun k => θ (i, k))
    (hf : ContDiffAt ℝ ∞ f (torusAngleMap ι n θ)) :
    unitaryAngleLaplacian (fun y => unitaryLieVandermonde y * f (torusAngleMap ι n y)) θ =
      unitaryLieVandermonde θ * unitaryLieTraceLaplacian p f (torusAngleMap ι n θ) := by
  let Φ := f ∘ torusAngleMap ι n
  let L : Angles →L[ℝ] A := (torusAngleMap ι n).toContinuousLinearMap
  have hL : ContDiffAt ℝ ∞ L θ := L.contDiff.contDiffAt
  have hΦ : ContDiffAt ℝ ∞ Φ θ := hf.comp θ hL
  have hrad := unitaryLieTraceLaplacian_invariant_radial hinv θ hθ hf
  dsimp only at hrad
  change unitaryAngleLaplacian (fun y => unitaryLieVandermonde y * Φ y) θ = _
  rw [unitaryAngleLaplacian_mul contDiff_lieVandermonde.contDiffAt hΦ,
    unitaryAngleLaplacian_unitaryLieVandermonde, zero_mul, zero_add,
    unitaryLieVandermonde_cross_term _ θ hθ, hrad, mul_add]
  congr 1
  simp only [collisionRoots, Pi.zero_apply, and_true, Finset.sum_filter, Fintype.sum_prod_type,
    rootDirection, Φ]

/-- On the regular set the angle Laplacian of the weighted orbital
integral is the weighted ambient quadratic expression of the orbital average. -/
theorem unitaryAngleLaplacian_weightedLieOrbital
    (μ : Measure G) [IsHaarMeasure μ] {F : A → ℂ}
    (hF : ContDiff ℝ ∞ F) (hS : HasCompactSupport F)
    (θ : Angles) (hθ : ∀ i, Injective fun k => θ (i, k)) :
    unitaryAngleLaplacian (unitaryWeightedLieOrbital μ F) θ =
      unitaryLieVandermonde θ *
        unitaryLieTraceLaplacian p (unitaryLieMatrixOrbitGroupIntegral μ F) (torusAngleMap ι n θ) := by
  let d (i : ι) (a : Fin n) : ℂ := (θ (i, a) : ℂ) * Complex.I
  have hd (i : ι) : Injective (d i) := fun _ _ he =>
    hθ i (Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero he))
  have hf := (contDiffAt_and_iteratedFDeriv_unitaryLieMatrixOrbitGroupIntegral μ hF hS d hd).1
  exact unitaryAngleLaplacian_weightedInvariant
    (unitaryLieMatrixOrbitGroupIntegral_conj μ F) θ hθ hf

end

end Langlands.RealReductive
