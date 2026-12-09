import Langlands.Representation.RealReductive.UnitaryRankOneCollisionLimit

/-!
# Odd normal derivatives of the rank-one weighted Lie orbital integral
-/

open Filter Function Langlands.Analysis MeasureTheory MeasureTheory.Measure MvPolynomial
open scoped ContDiff Distributions Matrix.Norms.Operator Topology

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Unique ι] [Fintype ι] [DecidableEq ι]

local notation "A" => ProductMatrices ι 2
local notation "Angles" => TorusAngles ι 2
local notation "Tests" => TestFunction (E := A) ⊤ ℂ ⊤
local notation "sig" => (fun _ : ι => 1)
local notation "G" => productUnitaryGroup ι 2 sig
local notation "v" => (unitaryRankOneCartanLine (ι := ι) 1)
local notation "D" => collisionDerivative ι 2 (0 : Angles)

omit [Fintype ι] [DecidableEq ι] in
private theorem rankOneNormalSquareSymbol_mem :
    (X ⟨default, 0⟩ - X ⟨default, 1⟩) ^ 2 ∈
      unitaryBlockCartanCoefficientAlgebra (ι := ι) ℂ (fun _ => 2) := by
  let C := unitaryBlockCartanCharpoly ℂ (fun _ : ι => 2) default
  have h₀ : C.coeff 0 = X ⟨default, 0⟩ * X ⟨default, 1⟩ := by
    simp [C, unitaryBlockCartanCharpoly, Fin.prod_univ_two, Polynomial.mul_coeff_zero]
  have h₁ : C.coeff 1 = -(X ⟨default, 0⟩ + X ⟨default, 1⟩) := by
    simp [C, unitaryBlockCartanCharpoly, Fin.prod_univ_two, Polynomial.coeff_X_sub_C_mul]
    ring
  have h : (X ⟨default, 0⟩ - X ⟨default, 1⟩) ^ 2 = C.coeff 1 ^ 2 - 4 * C.coeff 0 := by
    rw [h₀, h₁]
    ring
  rw [h]
  exact sub_mem (pow_mem (unitaryBlockCartanCharpoly_coeff_mem ℂ _ _ 1) _)
    (mul_mem (ofNat_mem _ _) (unitaryBlockCartanCharpoly_coeff_mem ℂ _ _ 0))

omit [DecidableEq ι] in
private theorem coordinateGermDerivative_rankOne_sub (x : Angles) :
    coordinateGermDerivative x (default, 0) - coordinateGermDerivative x (default, 1) =
      (SmoothComplexGerm.directionalDerivative x v).toLinearMap := by
  let _ : DecidableEq (ι × Fin 2) := Classical.decEq _
  have hv : (Pi.single (default, 0) 1 - Pi.single (default, 1) 1 : Angles) = v := by
    ext ⟨i, k⟩
    obtain rfl : i = default := Subsingleton.elim _ _
    fin_cases k <;> simp [unitaryRankOneCartanLine]
  apply LinearMap.ext
  intro a
  induction a using SmoothComplexGerm.inductionOn with
  | h f hf =>
    rw [LinearMap.sub_apply]
    change SmoothComplexGerm.directionalDerivative x (Pi.single (default, 0) 1)
        (SmoothComplexGerm.ofFun hf) -
        SmoothComplexGerm.directionalDerivative x (Pi.single (default, 1) 1)
          (SmoothComplexGerm.ofFun hf) =
        SmoothComplexGerm.directionalDerivative x v (SmoothComplexGerm.ofFun hf)
    simp only [SmoothComplexGerm.directionalDerivative_ofFun, ← SmoothComplexGerm.ofFun_sub]
    apply (SmoothComplexGerm.ofFun_eq_iff _ _).mpr
    exact Eventually.of_forall fun y => by simp only [← hv, map_sub]

private theorem eval_directionalDerivative_pow {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} (u : E) (j : ℕ)
    {f : E → ℂ} (hf : ContDiffAt ℝ ∞ f x) :
    SmoothComplexGerm.eval x
      (((SmoothComplexGerm.directionalDerivative x u).toLinearMap ^ j)
        (SmoothComplexGerm.ofFun hf)) = iteratedFDeriv ℝ j f x (fun _ => u) := by
  induction j generalizing f with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Module.End.mul_apply]
    change SmoothComplexGerm.eval x
      (((SmoothComplexGerm.directionalDerivative x u).toLinearMap ^ j)
        (SmoothComplexGerm.directionalDerivative x u (SmoothComplexGerm.ofFun hf))) = _
    rw [SmoothComplexGerm.directionalDerivative_ofFun, ih,
      iteratedFDeriv_succ_apply_right]
    let e := ContinuousLinearMap.apply ℝ ℂ u
    have h := e.iteratedFDeriv_comp_left (hf.fderiv_right (by simp))
      (by simp : (j : ℕ∞ω) ≤ ∞)
    exact congrArg (fun T => T (fun _ => u)) h

/-- An ambient test operator inducing the squared normal derivative on
the weighted orbital germs for singleton \(U(1,1)\). -/
def unitaryRankOneNormalSquareTest : Tests → Tests :=
  Classical.choose (exists_unitaryLieCartan_radialTest sig rankOneNormalSquareSymbol_mem)

omit [DecidableEq ι] in
private theorem weightedLieOrbitalGerm_normalSquareTest (μ : Measure G) [IsHaarMeasure μ]
    (θ : Angles) (hθ : θ ∈ unitaryLieRegularAngles) (F : Tests) :
    unitaryWeightedLieOrbitalGerm μ θ hθ (unitaryRankOneNormalSquareTest F) =
      ((SmoothComplexGerm.directionalDerivative θ v).toLinearMap ^ 2)
        (unitaryWeightedLieOrbitalGerm μ θ hθ F) := by
  have h := Classical.choose_spec
    (exists_unitaryLieCartan_radialTest sig rankOneNormalSquareSymbol_mem) μ θ hθ F
  simpa only [unitaryRankOneNormalSquareTest, map_pow, map_sub, rename_X,
    coordinateGermDifferential_X, coordinateGermDerivative_rankOne_sub] using h

omit [DecidableEq ι] in
private theorem weightedLieOrbitalGerm_iterate_normalSquareTest
    (μ : Measure G) [IsHaarMeasure μ] (θ : Angles)
    (hθ : θ ∈ unitaryLieRegularAngles) (F : Tests) (j : ℕ) :
    unitaryWeightedLieOrbitalGerm μ θ hθ ((unitaryRankOneNormalSquareTest^[j]) F) =
      ((SmoothComplexGerm.directionalDerivative θ v).toLinearMap ^ (2 * j))
        (unitaryWeightedLieOrbitalGerm μ θ hθ F) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', weightedLieOrbitalGerm_normalSquareTest, ih,
      show 2 * (j + 1) = 2 + 2 * j by omega, pow_add, Module.End.mul_apply]

/-- Every odd derivative in the normal direction has a common limit through
the regular locus at zero. Its value is the first derivative limit for an
iterate of the squared normal operator on tests. -/
theorem tendsto_unitaryRankOneOddDerivative (μ : Measure G) [IsHaarMeasure μ]
    (hμ : HasTraceDensity ι 2 μ (unitaryMatrices ι 2 sig) (unitaryLie ι 2 sig) 1)
    (F : Tests) (j : ℕ) :
    Tendsto (fun θ => iteratedFDeriv ℝ (2 * j + 1) (unitaryWeightedLieOrbital μ F) θ
        (fun _ => v)) (𝓝[unitaryLieRegularAngles] (0 : Angles))
      (𝓝 (unitaryRankOneCollisionLimit ((unitaryRankOneNormalSquareTest^[j]) F))) := by
  let F' := (unitaryRankOneNormalSquareTest^[j]) F
  have hlim := tendsto_unitaryRankOneCollisionLimit μ hμ F'.contDiff F'.hasCompactSupport
  apply hlim.congr'
  filter_upwards [eventually_mem_nhdsWithin] with θ hθ
  let d := (SmoothComplexGerm.directionalDerivative θ v).toLinearMap
  let g := unitaryWeightedLieOrbitalGerm μ θ hθ F
  let g' := unitaryWeightedLieOrbitalGerm μ θ hθ F'
  have hg : g' = (d ^ (2 * j)) g :=
    weightedLieOrbitalGerm_iterate_normalSquareTest μ θ hθ F j
  have hf := contDiffAt_unitaryWeightedLieOrbital μ F.contDiff F.hasCompactSupport hθ
  have hf' := contDiffAt_unitaryWeightedLieOrbital μ F'.contDiff F'.hasCompactSupport hθ
  rw [collisionDerivative_rankOne_zero, ← iteratedFDeriv_one_apply (fun _ => v),
    ← eval_directionalDerivative_pow v 1 hf', ← eval_directionalDerivative_pow v (2 * j + 1) hf]
  change SmoothComplexGerm.eval θ ((d ^ 1) g') =
    SmoothComplexGerm.eval θ ((d ^ (2 * j + 1)) g)
  rw [hg, add_comm (2 * j) 1, pow_add, Module.End.mul_apply]

end

end Langlands.RealReductive
