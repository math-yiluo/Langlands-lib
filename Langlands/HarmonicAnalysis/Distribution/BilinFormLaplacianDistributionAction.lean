import Langlands.HarmonicAnalysis.Distribution.BilinFormLaplacianTest
import Langlands.HarmonicAnalysis.Distribution.CoordinatesOnDistributionTests
import Langlands.HarmonicAnalysis.Distribution.NormalizedOpenChartDistribution

/-! # The constant quadratic action on open-domain distributions -/

open Module TopologicalSpace
open scoped ContDiff Distributions

set_option autoImplicit false

noncomputable section

namespace Langlands.HarmonicAnalysis

open Langlands.Analysis

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι] [DecidableEq ι] {Ω : Opens E}

local notation "Tests" => 𝓓(Ω, ℝ)
local notation "Ops" => (Tests →L[ℝ] Tests)

omit [FiniteDimensional ℝ E] in
private theorem sum_directionalDerivativeOnTests_skew_eq_zero
    (B : LinearMap.BilinForm ℝ E) (hB : B.Nondegenerate) (b : Basis ι ℝ E)
    (A : E →L[ℝ] E) (hA : ∀ v w, B (A v) w = -B v (A w)) :
    let d := B.dualBasis hB b
    let D : E →ₗ[ℝ] Ops := directionalDerivativeOnTests
    (∑ i, D (A (b i)) * D (d i)) + (∑ j, D (b j) * D (A (d j))) = 0 := by
  intro d D
  have hcoef (i j : ι) : d.repr (A (d j)) i = -(b.repr (A (b i)) j) := by
    change (B.dualBasis hB b).repr (A (d j)) i = _
    rw [LinearMap.BilinForm.dualBasis_repr_apply, hA, bilinForm_dualBasis_apply_eq_repr]
  have h₁ (i : ι) :
      D (A (b i)) * D (d i) = ∑ j, b.repr (A (b i)) j • (D (b j) * D (d i)) := by
    conv_lhs => rw [← b.sum_repr (A (b i)), map_sum, Finset.sum_mul]
    simp only [map_smul, smul_mul_assoc]
  have h₂ (j : ι) :
      D (b j) * D (A (d j)) = ∑ i, -(b.repr (A (b i)) j) • (D (b j) * D (d i)) := by
    conv_lhs => rw [← d.sum_repr (A (d j)), map_sum, Finset.mul_sum]
    simp only [map_smul, mul_smul_comm, hcoef]
  simp_rw [h₁, h₂]
  rw [Finset.sum_comm (f := fun i j ↦ b.repr (A (b i)) j • (D (b j) * D (d i))),
    ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, neg_smul, add_neg_cancel, Finset.sum_const_zero]

/-- The quadratic test operator commutes with the transpose derivative of
a linear field that is skew for the bilinear form. -/
theorem commute_bilinFormLaplacianTestCLM_linearField
    (B : LinearMap.BilinForm ℝ E) (hB : B.Nondegenerate) (b : Basis ι ℝ E)
    (A : E →L[ℝ] E) (hA : ∀ v w, B (A v) w = -B v (A w)) :
    Commute (bilinFormLaplacianTestCLM (Ω := Ω) B hB b)
      (vectorFieldDivergenceTest A.contDiff.contDiffOn) := by
  apply Commute.symm
  let R : Ops := vectorFieldDivergenceTest A.contDiff.contDiffOn
  let D : E →ₗ[ℝ] Ops := directionalDerivativeOnTests
  let d := B.dualBasis hB b
  have hD (v : E) : R * D v = D v * R + D (A v) :=
    vectorFieldDivergenceTest_linear_mul_directionalDerivativeOnTests A v
  have h (i : ι) :
      R * (D (b i) * D (d i)) = (D (b i) * D (d i)) * R +
        D (A (b i)) * D (d i) + D (b i) * D (A (d i)) := by
    rw [← mul_assoc, hD, add_mul, mul_assoc (D (b i)) R, hD, mul_add, ← mul_assoc]
    abel
  change R * (∑ i, D (b i) * D (d i)) = (∑ i, D (b i) * D (d i)) * R
  rw [Finset.mul_sum, Finset.sum_mul]
  simp only [h, Finset.sum_add_distrib, add_assoc]
  have hz : (∑ i, D (A (b i)) * D (d i)) + (∑ i, D (b i) * D (A (d i))) = 0 :=
    sum_directionalDerivativeOnTests_skew_eq_zero (Ω := Ω) B hB b A hA
  rw [hz, add_zero]

/-- The transpose of the quadratic test operator acts complex linearly on
distributions. -/
def bilinFormLaplacianDistributionAction (B : LinearMap.BilinForm ℝ E) (hB : B.Nondegenerate)
    (b : Basis ι ℝ E) : End ℂ (𝓓'(Ω, ℂ)) where
  toFun T := T.comp (bilinFormLaplacianTestCLM B hB b)
  map_add' T S := by apply DFunLike.ext; intro f; rfl
  map_smul' c T := by apply DFunLike.ext; intro f; rfl

omit [FiniteDimensional ℝ E] in
@[simp]
theorem bilinFormLaplacianDistributionAction_apply
    (B : LinearMap.BilinForm ℝ E) (hB : B.Nondegenerate) (b : Basis ι ℝ E)
    (T : 𝓓'(Ω, ℂ)) (f : Tests) :
    bilinFormLaplacianDistributionAction B hB b T f = T (bilinFormLaplacianTestCLM B hB b f) :=
  rfl

/-- The transpose quadratic action commutes with the distribution derivative
along a linear field skew for the form. -/
theorem commute_bilinFormLaplacianDistributionAction_linearField
    (B : LinearMap.BilinForm ℝ E) (hB : B.Nondegenerate) (b : Basis ι ℝ E)
    (A : E →L[ℝ] E) (hA : ∀ v w, B (A v) w = -B v (A w)) :
    Commute (bilinFormLaplacianDistributionAction (Ω := Ω) B hB b)
      (linearFieldDistributionAction A) := by
  apply LinearMap.ext
  intro T
  apply DFunLike.ext
  intro f
  exact congrArg T
    (DFunLike.congr_fun
      (commute_bilinFormLaplacianTestCLM_linearField B hB b A hA).eq f).symm

omit [FiniteDimensional ℝ E] in
theorem restrictOpenDistribution_bilinFormLaplacianDistributionAction {V : Opens E} (hV : V ≤ Ω)
    (B : LinearMap.BilinForm ℝ E) (hB : B.Nondegenerate) (b : Basis ι ℝ E)
    (T : 𝓓'(Ω, ℂ)) :
    restrictOpenDistribution hV (bilinFormLaplacianDistributionAction B hB b T) =
      bilinFormLaplacianDistributionAction B hB b (restrictOpenDistribution hV T) := by
  apply DFunLike.ext
  intro f
  let j : 𝓓(V, ℝ) →L[ℝ] 𝓓(Ω, ℝ) := TestFunction.monoCLM ℝ
  change T (bilinFormLaplacianTestCLM B hB b (j f)) =
    T (j (bilinFormLaplacianTestCLM B hB b f))
  apply congrArg T
  have hj (g : 𝓓(V, ℝ)) : ((j g : 𝓓(Ω, ℝ)) : E → ℝ) = g := by simp [j, hV]
  ext x
  rw [congrFun (hj _) x, bilinFormLaplacianTestCLM_apply, bilinFormLaplacianTestCLM_apply, hj]

end Langlands.HarmonicAnalysis
