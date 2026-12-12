import Langlands.HarmonicAnalysis.Distribution.BilinFormLaplacianWeightedTest
import Langlands.HarmonicAnalysis.Distribution.LocalDensityDivergence
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section

open Function MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Distributions

namespace Langlands.HarmonicAnalysis

open Langlands.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {U : Opens F} {ι : Type*} [Fintype ι] [DecidableEq ι]
  (B : LinearMap.BilinForm ℝ F) (hB : B.Nondegenerate) (b : Basis ι ℝ F)

private def densityCoefficient (σ : F → ℝ) (i : ι) (x : F) : ℝ :=
  fderiv ℝ σ x (B.dualBasis hB b i) / σ x

omit [FiniteDimensional ℝ F] in
private theorem contDiffOn_densityCoefficient {σ : F → ℝ} (hσ : ContDiffOn ℝ ∞ σ U)
    (hpos : ∀ x ∈ U, 0 < σ x) (i : ι) :
    ContDiffOn ℝ ∞ (densityCoefficient B hB b σ i) U :=
  ((hσ.fderiv_of_isOpen U.isOpen (by simp)).clm_apply contDiffOn_const).div hσ
    (fun x hx => (hpos x hx).ne')

/-- The gradient of the logarithm of a positive density relative to the form. -/
def bilinFormDensityDrift (σ : F → ℝ) (x : F) : F :=
  ∑ i, densityCoefficient B hB b σ i x • b i

omit [FiniteDimensional ℝ F] in
theorem contDiffOn_bilinFormDensityDrift {σ : F → ℝ} (hσ : ContDiffOn ℝ ∞ σ U)
    (hpos : ∀ x ∈ U, 0 < σ x) :
    ContDiffOn ℝ ∞ (bilinFormDensityDrift B hB b σ) U :=
  ContDiffOn.sum fun i _ =>
    (contDiffOn_densityCoefficient B hB b hσ hpos i).smul contDiffOn_const

omit [FiniteDimensional ℝ F] in
theorem bilinFormDensityDrift_pairing (hs : B.IsSymm) (σ : F → ℝ) (x v : F) :
    B (bilinFormDensityDrift B hB b σ x) v = fderiv ℝ σ x v / σ x := by
  let d := B.dualBasis hB b
  have hb : B.dualBasis hB d = b := B.dualBasis_dualBasis hB hs b
  have hdual (i : ι) : B (b i) v = d.repr v i := by
    rw [← hb]
    exact bilinForm_dualBasis_apply_eq_repr B hB d i v
  unfold bilinFormDensityDrift
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hdual,
    densityCoefficient]
  calc
    _ = (∑ i, d.repr v i * fderiv ℝ σ x (d i)) / σ x := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = fderiv ℝ σ x v / σ x := by
      congr 1
      have h := congrArg (fderiv ℝ σ x) (d.sum_repr v)
      rw [map_sum] at h
      simpa only [map_smul, smul_eq_mul] using h

/-- The radial test operator for a positive density multiplies the gradient
    of the density-divided test by the density and takes its divergence. -/
def bilinFormDensityRadialTestCLM {σ : F → ℝ} (hσ : ContDiffOn ℝ ∞ σ U)
    (hpos : ∀ x ∈ U, 0 < σ x) : 𝓓(U, ℝ) →L[ℝ] 𝓓(U, ℝ) :=
  let d := B.dualBasis hB b
  (∑ i : ι, (TestFunction.lineDerivCLM ℝ (n := ⊤) (b i)).comp
    ((localScalarMultiplierCLM hσ).comp (TestFunction.lineDerivCLM ℝ (d i)))).comp
      (localScalarMultiplierCLM (hσ.inv fun x hx => (hpos x hx).ne'))

private theorem density_mul_lineDerivCLM_div_density
    {σ : F → ℝ} (hσ : ContDiffOn ℝ ∞ σ U) (hpos : ∀ x ∈ U, 0 < σ x) (i : ι)
    (g : 𝓓(U, ℝ)) :
    localScalarMultiplierCLM hσ (TestFunction.lineDerivCLM ℝ (B.dualBasis hB b i)
        (localScalarMultiplierCLM (hσ.inv fun x hx => (hpos x hx).ne') g)) =
      TestFunction.lineDerivCLM ℝ (B.dualBasis hB b i) g -
        localScalarMultiplierCLM (contDiffOn_densityCoefficient B hB b hσ hpos i) g := by
  let d := B.dualBasis hB b i
  let a := localScalarMultiplierCLM (hσ.inv fun x hx => (hpos x hx).ne') g
  have hga : (g : F → ℝ) = (a : F → ℝ) * σ := by
    funext x
    by_cases hx : x ∈ U
    · change g x = g x * (σ x)⁻¹ * σ x
      rw [mul_assoc, inv_mul_cancel₀ (hpos x hx).ne', mul_one]
    · simp [g.zero_on_compl hx, a.zero_on_compl hx]
  ext x
  by_cases hx : x ∈ U
  · have hs := ((hσ.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have ha := (a.contDiff.differentiable (by simp) x).hasFDerivAt
    have h := DFunLike.congr_fun (ha.mul hs).fderiv d
    have hder : fderiv ℝ (g : F → ℝ) x d =
        a x * fderiv ℝ σ x d + σ x * fderiv ℝ (a : F → ℝ) x d := by
      rw [hga]
      exact h
    change (localScalarMultiplierCLM hσ (TestFunction.lineDerivCLM ℝ d a)) x =
      (TestFunction.lineDerivCLM ℝ d g -
        localScalarMultiplierCLM (contDiffOn_densityCoefficient B hB b hσ hpos i) g : 𝓓(U, ℝ)) x
    simp only [localScalarMultiplierCLM_apply, lineDerivCLM_smoothTest_apply, sub_apply, hder]
    change fderiv ℝ (a : F → ℝ) x d * σ x =
      (g x * (σ x)⁻¹ * fderiv ℝ σ x d + σ x * fderiv ℝ (a : F → ℝ) x d) -
        g x * (fderiv ℝ σ x d / σ x)
    ring
  · exact (TestFunction.zero_on_compl _ hx).trans (TestFunction.zero_on_compl _ hx).symm

set_option maxHeartbeats 1400000 in
/-- The normalized radial operator is the constant quadratic plus the
    divergence-transpose of the logarithmic density drift. -/
theorem bilinFormDensityRadialTestCLM_eq_add_divergence
    {σ : F → ℝ} (hσ : ContDiffOn ℝ ∞ σ U) (hpos : ∀ x ∈ U, 0 < σ x)
    (g : 𝓓(U, ℝ)) :
    bilinFormDensityRadialTestCLM B hB b hσ hpos g =
      bilinFormLaplacianTestCLM B hB b g +
        vectorFieldDivergenceTest (contDiffOn_bilinFormDensityDrift B hB b hσ hpos) g := by
  let d := B.dualBasis hB b
  let H₁ (i : ι) := (TestFunction.lineDerivCLM ℝ (b i) : 𝓓(U, ℝ) →L[ℝ] 𝓓(U, ℝ))
    (TestFunction.lineDerivCLM ℝ (d i) g)
  let M (i : ι) := localScalarMultiplierCLM (contDiffOn_densityCoefficient B hB b hσ hpos i) g
  let H₂ (i : ι) : 𝓓(U, ℝ) := TestFunction.lineDerivCLM ℝ (b i) (M i)
  have hR : bilinFormDensityRadialTestCLM B hB b hσ hpos g = (∑ i, H₁ i) - ∑ i, H₂ i := by
    unfold bilinFormDensityRadialTestCLM
    simp only [ContinuousLinearMap.comp_apply, sum_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [density_mul_lineDerivCLM_div_density B hB b hσ hpos i g, map_sub]
  have hL : bilinFormLaplacianTestCLM B hB b g = ∑ i, H₁ i := by
    unfold bilinFormLaplacianTestCLM
    simp only [sum_apply, ContinuousLinearMap.comp_apply, H₁, d]
  rw [hR, hL, sub_eq_add_neg]
  apply congrArg (fun q : 𝓓(U, ℝ) => (∑ i, H₁ i) + q)
  ext x
  by_cases hx : x ∈ U
  · let β := densityCoefficient B hB b σ
    let W := bilinFormDensityDrift B hB b σ
    let V (i : ι) (_ : F) := b i
    have htrace : vectorFieldDivergence W x = ∑ i, fderiv ℝ (β i) x (b i) := by
      have h := densityWeightedDivergence_weightedSum_of_zero
        (ρ := fun _ => 1) (V := V) (β := β) (W := W)
        (fun _ => contDiffOn_const) (contDiffOn_densityCoefficient B hB b hσ hpos)
        (fun _ _ => rfl) (fun _ _ _ => by simp [V]) hx
      simpa [densityWeightedDivergence] using h
    have hd (i : ι) : H₂ i x =
        g x * fderiv ℝ (β i) x (b i) + β i x * fderiv ℝ g x (b i) := by
      change TestFunction.lineDerivCLM ℝ (b i) (M i) x = _
      rw [lineDerivCLM_smoothTest_apply]
      have heq : (M i : F → ℝ) = (g : F → ℝ) * β i := funext (localScalarMultiplierCLM_apply _ _)
      have hg := (g.contDiff.differentiable (by simp) x).hasFDerivAt
      have hb := (((contDiffOn_densityCoefficient B hB b hσ hpos i).contDiffAt
        (U.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
      rw [heq, (hg.mul hb).fderiv]
      rfl
    change -(((∑ i, H₂ i : 𝓓(U, ℝ)) : F → ℝ) x) = vectorFieldDivergenceTest
      (contDiffOn_bilinFormDensityDrift B hB b hσ hpos) g x
    have hsum : ((∑ i, H₂ i : 𝓓(U, ℝ)) : F → ℝ) x = ∑ i, H₂ i x := by
      change (FunLike.coeAddMonoidHom 𝓓(U, ℝ) F ℝ (∑ i, H₂ i)) x = _
      rw [map_sum, Finset.sum_apply]
      rfl
    simp only [hsum, vectorFieldDivergenceTest_apply, hd]
    change -(∑ i, _) = -(fderiv ℝ g x (∑ i, β i x • b i) + g x * vectorFieldDivergence W x)
    rw [htrace, map_sum, Finset.mul_sum, Finset.sum_add_distrib, add_comm]
    simp only [map_smul, smul_eq_mul]
  · exact (TestFunction.zero_on_compl _ hx).trans (TestFunction.zero_on_compl _ hx).symm

omit [Fintype ι] [DecidableEq ι] in
set_option maxHeartbeats 1500000 in
/-- The square-root normalization conjugates the radial operator on tests
    to the constant quadratic with its scalar weight potential subtracted. -/
theorem bilinFormDensityRadialTestCLM_comp_sqrt
    (hs : B.IsSymm) {σ : F → ℝ} (hσ : ContDiffOn ℝ ∞ σ U) (hpos : ∀ x ∈ U, 0 < σ x) :
    let δ (x : F) := Real.sqrt (σ x)
    let hδ : ContDiffOn ℝ ∞ δ U := hσ.sqrt fun x hx => (hpos x hx).ne'
    let hδne (x : F) (hx : x ∈ U) := (Real.sqrt_pos.mpr (hpos x hx)).ne'
    let b := Module.finBasis ℝ F
    let hP := contDiffOn_bilinFormLaplacianWeightPotential B hB hδ hδne
    (bilinFormDensityRadialTestCLM B hB b hσ hpos).comp (localScalarMultiplierCLM hδ) =
      (localScalarMultiplierCLM hδ).comp
        (bilinFormLaplacianTestCLM B hB b - localScalarMultiplierCLM hP) := by
  intro δ hδ hδne b hP
  let W := bilinFormDensityDrift B hB b σ
  have hW := contDiffOn_bilinFormDensityDrift B hB b hσ hpos
  have hpair (x : F) (hx : x ∈ U) (v : F) :
      fderiv ℝ δ x v = (δ x / 2) * B (W x) v := by
    have hσ' := ((hσ.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have hd := ((Real.hasStrictDerivAt_sqrt (hpos x hx).ne').hasDerivAt.comp_hasFDerivAt
      x hσ').fderiv
    change fderiv ℝ δ x = _ at hd
    rw [hd, bilinFormDensityDrift_pairing B hB b hs]
    change (1 / (2 * δ x)) * fderiv ℝ σ x v = δ x / 2 * (fderiv ℝ σ x v / σ x)
    have hsq : δ x ^ 2 = σ x := Real.sq_sqrt (hpos x hx).le
    rw [← hsq]
    have hδx : δ x ≠ 0 := hδne x hx
    field_simp [hδx]
  have hinter := bilinFormLaplacianTestCLM_comp_weightPotential B hB hs hδ hδne hW hpair
  apply ContinuousLinearMap.ext
  intro g
  change bilinFormDensityRadialTestCLM B hB b hσ hpos (localScalarMultiplierCLM hδ g) = _
  rw [bilinFormDensityRadialTestCLM_eq_add_divergence B hB b hσ hpos]
  exact (DFunLike.congr_fun hinter g).symm

end Langlands.HarmonicAnalysis
