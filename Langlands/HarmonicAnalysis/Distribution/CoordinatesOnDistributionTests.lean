import Langlands.HarmonicAnalysis.Distribution.LinearTestCoordinates
import Langlands.HarmonicAnalysis.Distribution.EulerDistributionAction

/-!
# Coordinate derivatives and multipliers on distribution tests

Directional differentiation and multiplication by linear forms satisfy
the Weyl commutation relations on real compactly supported smooth tests.
-/

noncomputable section

open Module TopologicalSpace
open scoped ContDiff Distributions

namespace Langlands.HarmonicAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Opens E}

local notation "Tests" => 𝓓(Ω, ℝ)
local notation "TestOperators" => (Tests →L[ℝ] Tests)

/-- Directional differentiation, linear in the direction. -/
def directionalDerivativeOnTests : E →ₗ[ℝ] TestOperators where
  toFun := TestFunction.lineDerivCLM ℝ
  map_add' v w := by
    apply ContinuousLinearMap.ext
    intro f
    ext x
    change (TestFunction.lineDerivCLM ℝ (v + w) f : Tests) x =
      (TestFunction.lineDerivCLM ℝ v f : Tests) x + (TestFunction.lineDerivCLM ℝ w f : Tests) x
    simp only [lineDerivCLM_smoothTest_apply, map_add]
  map_smul' c v := by
    apply ContinuousLinearMap.ext
    intro f
    ext x
    change (TestFunction.lineDerivCLM ℝ (c • v) f : Tests) x =
      c • (TestFunction.lineDerivCLM ℝ v f : Tests) x
    simp only [lineDerivCLM_smoothTest_apply, map_smul]

omit [FiniteDimensional ℝ E] in
@[simp]
theorem directionalDerivativeOnTests_apply (v : E) (f : Tests) (x : E) :
    directionalDerivativeOnTests v f x = fderiv ℝ f x v :=
  lineDerivCLM_smoothTest_apply v f x

/-- Multiplication by a real continuous linear form, linear in the form. -/
def linearMultiplierOnTests : (E →L[ℝ] ℝ) →ₗ[ℝ] TestOperators where
  toFun ℓ := localScalarMultiplierCLM ℓ.contDiff.contDiffOn
  map_add' ℓ m := by
    apply ContinuousLinearMap.ext
    intro f
    ext x
    change f x * (ℓ x + m x) = f x * ℓ x + f x * m x
    exact mul_add _ _ _
  map_smul' c ℓ := by
    apply ContinuousLinearMap.ext
    intro f
    ext x
    change f x * (c * ℓ x) = c * (f x * ℓ x)
    ring

@[simp]
theorem linearMultiplierOnTests_apply (ℓ : E →L[ℝ] ℝ) (f : Tests) (x : E) :
    linearMultiplierOnTests ℓ f x = f x * ℓ x := rfl

omit [FiniteDimensional ℝ E] in
theorem tsupport_directionalDerivativeOnTests_subset (v : E) (f : Tests) :
    tsupport (directionalDerivativeOnTests v f) ⊆ tsupport f := by
  have he : directionalDerivativeOnTests v f =
      smoothVectorFieldDerivativeTest (contDiffOn_const (c := v)) f := by
    ext x
    exact directionalDerivativeOnTests_apply v f x
  rw [he]
  exact tsupport_smoothVectorFieldDerivativeTest_subset _ _

theorem tsupport_linearMultiplierOnTests_subset (ℓ : E →L[ℝ] ℝ) (f : Tests) :
    tsupport (linearMultiplierOnTests ℓ f) ⊆ tsupport f := tsupport_mul_subset_left

omit [FiniteDimensional ℝ E] in
private theorem fderiv_directionalDerivativeOnTests
    (v : E) (f : Tests) (x w : E) :
    fderiv ℝ (directionalDerivativeOnTests v f) x w = fderiv ℝ (fderiv ℝ f) x w v := by
  have hf : ContDiff ℝ ∞ (fderiv ℝ f) := f.contDiff.fderiv_right (by simp)
  have hd := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x
    ((hf.differentiable (by simp) x).hasFDerivAt)
  have he : (directionalDerivativeOnTests v f : E → ℝ) =
      (ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ f :=
    funext fun y => directionalDerivativeOnTests_apply v f y
  rw [he, hd.fderiv]
  rfl

omit [FiniteDimensional ℝ E] in
theorem commute_directionalDerivativeOnTests (v w : E) :
    Commute (directionalDerivativeOnTests (Ω := Ω) v) (directionalDerivativeOnTests w) := by
  apply ContinuousLinearMap.ext
  intro f
  ext x
  change directionalDerivativeOnTests v (directionalDerivativeOnTests w f) x =
    directionalDerivativeOnTests w (directionalDerivativeOnTests v f) x
  simp only [directionalDerivativeOnTests_apply, fderiv_directionalDerivativeOnTests]
  exact f.contDiff.contDiffAt.isSymmSndFDerivAt (by simp) v w

theorem commute_linearMultiplierOnTests (ℓ m : E →L[ℝ] ℝ) :
    Commute (linearMultiplierOnTests (Ω := Ω) ℓ) (linearMultiplierOnTests m) := by
  apply ContinuousLinearMap.ext
  intro f
  ext x
  change linearMultiplierOnTests ℓ (linearMultiplierOnTests m f) x =
    linearMultiplierOnTests m (linearMultiplierOnTests ℓ f) x
  simp only [linearMultiplierOnTests_apply]
  ring

/-- Commuting a directional derivative past a linear multiplier leaves
the value of the linear form on the direction as a scalar operator. -/
theorem directionalDerivativeOnTests_mul_linearMultiplierOnTests (v : E) (ℓ : E →L[ℝ] ℝ) :
    directionalDerivativeOnTests (Ω := Ω) v * linearMultiplierOnTests ℓ =
      linearMultiplierOnTests ℓ * directionalDerivativeOnTests v + ℓ v • 1 := by
  apply ContinuousLinearMap.ext
  intro f
  ext x
  change directionalDerivativeOnTests v (linearMultiplierOnTests ℓ f) x =
    linearMultiplierOnTests ℓ (directionalDerivativeOnTests v f) x + ℓ v * f x
  have hM : (linearMultiplierOnTests ℓ f : E → ℝ) = (f : E → ℝ) * ℓ :=
    funext (linearMultiplierOnTests_apply ℓ f)
  have hf := (f.contDiff.differentiable (by simp) x).hasFDerivAt
  rw [directionalDerivativeOnTests_apply, hM, (hf.mul ℓ.hasFDerivAt).fderiv,
    linearMultiplierOnTests_apply, directionalDerivativeOnTests_apply]
  change f x * ℓ v + ℓ x * fderiv ℝ f x v = fderiv ℝ f x v * ℓ x + ℓ v * f x
  ring

/-- Expand linear vector-field differentiation in any finite basis. -/
theorem vectorFieldDivergenceTest_linear_eq_sum {ι : Type*} [Fintype ι]
    (b : Basis ι ℝ E) (A : E →L[ℝ] E) :
    vectorFieldDivergenceTest (Ω := Ω) A.contDiff.contDiffOn =
      -(∑ i, linearMultiplierOnTests ((b.coord i).toContinuousLinearMap.comp A) *
        directionalDerivativeOnTests (b i)) - LinearMap.trace ℝ E A.toLinearMap • 1 := by
  apply ContinuousLinearMap.ext
  intro f
  ext x
  simp only [sub_apply, neg_apply, sum_apply, smul_apply]
  change vectorFieldDivergenceTest A.contDiff.contDiffOn f x =
    -(∑ i, linearMultiplierOnTests ((b.coord i).toContinuousLinearMap.comp A)
      (directionalDerivativeOnTests (b i) f) x) - LinearMap.trace ℝ E A.toLinearMap * f x
  simp only [vectorFieldDivergenceTest_apply, vectorFieldDivergence_linear,
    directionalDerivativeOnTests_apply, linearMultiplierOnTests_apply,
    ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
  have hsum : (∑ i, fderiv ℝ f x (b i) * b.coord i (A x)) = fderiv ℝ f x (A x) := by
    calc
      _ = ∑ i, fderiv ℝ f x (b.coord i (A x) • b i) := by
        simp only [map_smul, smul_eq_mul, mul_comm]
      _ = _ := by rw [← map_sum]; exact congrArg (fderiv ℝ f x) (b.sum_repr (A x))
  rw [hsum]
  ring

/-- Commuting the transpose field derivative past a constant derivative
gives the derivative in the image of that direction under the field map. -/
theorem vectorFieldDivergenceTest_linear_mul_directionalDerivativeOnTests
    (A : E →L[ℝ] E) (v : E) :
    vectorFieldDivergenceTest (Ω := Ω) A.contDiff.contDiffOn * directionalDerivativeOnTests v =
      directionalDerivativeOnTests v * vectorFieldDivergenceTest A.contDiff.contDiffOn +
        directionalDerivativeOnTests (A v) := by
  let b := Module.finBasis ℝ E
  let D : E →ₗ[ℝ] TestOperators := directionalDerivativeOnTests
  let M : (E →L[ℝ] ℝ) →ₗ[ℝ] TestOperators := linearMultiplierOnTests
  let ℓ (i : Fin (finrank ℝ E)) := (b.coord i).toContinuousLinearMap.comp A
  let S := ∑ i, M (ℓ i) * D (b i)
  have hD (i : Fin (finrank ℝ E)) :
      D v * (M (ℓ i) * D (b i)) =
        (M (ℓ i) * D (b i)) * D v + ℓ i v • D (b i) := by
    rw [← mul_assoc, directionalDerivativeOnTests_mul_linearMultiplierOnTests v (ℓ i),
      add_mul, smul_mul_assoc, one_mul, mul_assoc,
      (commute_directionalDerivativeOnTests v (b i)).eq, ← mul_assoc]
  have hDsum : ∑ i, ℓ i v • D (b i) = D (A v) := by
    simp_rw [← map_smul D]
    rw [← map_sum D]
    exact congrArg D (b.sum_repr (A v))
  have hS : D v * S = S * D v + D (A v) := by
    change D v * (∑ i, M (ℓ i) * D (b i)) =
      (∑ i, M (ℓ i) * D (b i)) * D v + D (A v)
    rw [Finset.mul_sum, Finset.sum_mul, ← hDsum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hD i
  rw [vectorFieldDivergenceTest_linear_eq_sum b A]
  change (-S - LinearMap.trace ℝ E A.toLinearMap • 1) * D v =
    D v * (-S - LinearMap.trace ℝ E A.toLinearMap • 1) + D (A v)
  rw [sub_mul, neg_mul, smul_mul_assoc, one_mul, mul_sub, mul_neg, mul_smul_comm, mul_one, hS]
  abel

/-- Commuting the transpose field derivative past a linear multiplier
gives the negative multiplier by the form composed with the field map. -/
theorem vectorFieldDivergenceTest_linear_mul_linearMultiplierOnTests
    (A : E →L[ℝ] E) (m : E →L[ℝ] ℝ) :
    vectorFieldDivergenceTest (Ω := Ω) A.contDiff.contDiffOn * linearMultiplierOnTests m =
      linearMultiplierOnTests m * vectorFieldDivergenceTest A.contDiff.contDiffOn -
        linearMultiplierOnTests (m.comp A) := by
  let b := Module.finBasis ℝ E
  let D : E →ₗ[ℝ] TestOperators := directionalDerivativeOnTests
  let M : (E →L[ℝ] ℝ) →ₗ[ℝ] TestOperators := linearMultiplierOnTests
  let ℓ (i : Fin (finrank ℝ E)) := (b.coord i).toContinuousLinearMap.comp A
  let S := ∑ i, M (ℓ i) * D (b i)
  have hM (i : Fin (finrank ℝ E)) :
      (M (ℓ i) * D (b i)) * M m =
        M m * (M (ℓ i) * D (b i)) + m (b i) • M (ℓ i) := by
    rw [mul_assoc, directionalDerivativeOnTests_mul_linearMultiplierOnTests (b i) m,
      mul_add, mul_smul_comm, mul_one, ← mul_assoc,
      (commute_linearMultiplierOnTests (ℓ i) m).eq, mul_assoc]
  have hℓsum : ∑ i, m (b i) • ℓ i = m.comp A := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [sum_apply, smul_apply, smul_eq_mul, ℓ, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap']
    have h := congrArg m (b.sum_repr (A x))
    simpa only [map_sum, map_smul, smul_eq_mul, mul_comm, Basis.coord_apply] using h
  have hMsum : ∑ i, m (b i) • M (ℓ i) = M (m.comp A) := by
    simp_rw [← map_smul M]
    rw [← map_sum M, hℓsum]
  have hS : S * M m = M m * S + M (m.comp A) := by
    change (∑ i, M (ℓ i) * D (b i)) * M m =
      M m * (∑ i, M (ℓ i) * D (b i)) + M (m.comp A)
    rw [Finset.sum_mul, Finset.mul_sum, ← hMsum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hM i
  rw [vectorFieldDivergenceTest_linear_eq_sum b A]
  change (-S - LinearMap.trace ℝ E A.toLinearMap • 1) * M m =
    M m * (-S - LinearMap.trace ℝ E A.toLinearMap • 1) - M (m.comp A)
  rw [sub_mul, neg_mul, smul_mul_assoc, one_mul, mul_sub, mul_neg, mul_smul_comm, mul_one, hS]
  abel

end Langlands.HarmonicAnalysis
