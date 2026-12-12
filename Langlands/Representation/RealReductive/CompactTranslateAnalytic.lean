import Langlands.Representation.RealReductive.CompactTranslateLaplacian
import Langlands.Representation.RealReductive.KFiniteAnalytic
import Langlands.Representation.RealReductive.ProductChartInverse

/-! # Analyticity of scalar compact translates in exponential coordinates -/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.LinearLieGroup Langlands.Analysis

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {f : G → ℂ}

local instance scalarAnalyticNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance scalarAnalyticNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
local instance scalarAnalyticExpCharts : ChartedSpace R.lieAlgebra G := R.expChartedSpace

namespace RealReductiveGroup

local notation "S" => R.smoothScalarFunctions
local notation "derivR" => R.smoothScalarRightDerivative

variable {N : ℕ}

/-- Evaluate a word of right derivatives of a smooth scalar function in a left
translate of the product exponential chart. -/
def smoothScalarChartWord (Y : Fin N → R.lieAlgebra) (p : S) (g : G)
    (w : List (Fin N)) (s : Fin N → ℝ) : ℂ :=
  ((w.map fun i => derivR (Y i)).prod p : G → ℂ) (g * R.productChart Y s)

private theorem continuous_smoothScalarChartWord (Y : Fin N → R.lieAlgebra)
    (p : S) (g : G) (w : List (Fin N)) :
    Continuous (R.smoothScalarChartWord Y p g w) :=
  ((w.map fun i => derivR (Y i)).prod p).property.continuous.comp
    (continuous_const.mul (R.continuous_productChart Y))

private theorem hasDerivAt_smoothScalarChartWord (Y : Module.Basis (Fin N) ℝ R.lieAlgebra)
    (p : S) (g : G) (w : List (Fin N)) (s : Fin N → ℝ) (j : Fin N) :
    HasDerivAt (fun t => R.smoothScalarChartWord Y p g w (Function.update s j t))
      (∑ i, R.chartCoeff Y s j i • R.smoothScalarChartWord Y p g (i :: w) s) (s j) := by
  let q : S := (w.map fun i => derivR (Y i)).prod p
  let X := R.adjoint (R.chartTail Y s j)⁻¹ (Y j)
  let y := g * R.productChart Y s
  have h := (R.hasDerivAt_smoothScalarRightDerivative X q y).scomp_of_eq (s j)
    ((hasDerivAt_id (s j)).sub_const (s j)) (sub_self (s j)).symm
  have hX : derivR X = ∑ i, (Y.repr X i : ℂ) • derivR (Y i) := by
    simpa only [R.smoothScalarRightLieAction_real, Y.sum_repr] using
      dπ_one_tmul_sum R.smoothScalarRightLieAction (fun i => Y.repr X i) Y
  have hval : (derivR X q : G → ℂ) y =
      ∑ i, R.chartCoeff Y s j i • R.smoothScalarChartWord Y p g (i :: w) s := by
    rw [hX, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, smoothScalarChartWord,
      List.map_cons, List.prod_cons, Module.End.mul_apply, q, y, chartCoeff, X,
      Complex.real_smul, smul_eq_mul]
  rw [one_smul, hval] at h
  have heq : (fun t => R.smoothScalarChartWord Y p g w (Function.update s j t)) =
      (fun t => (q : G → ℂ) (y * R.exp (t • X))) ∘ (fun t => id t - s j) := by
    funext t
    have he := R.productChart_update_add Y s j (t - s j)
    rw [show s j + (t - s j) = t by ring] at he
    simpa only [smoothScalarChartWord, q, y, X, Function.comp_apply, id_eq, mul_assoc]
      using congrArg (fun z : G => (q : G → ℂ) (g * z)) he
  rwa [← heq] at h

private theorem smoothScalarChartWord_cons_eq_fderiv (Y : Module.Basis (Fin N) ℝ R.lieAlgebra)
    (p : S) (g : G) (i : Fin N) (w : List (Fin N)) {x : EuclideanSpace ℝ (Fin N)}
    (hx : IsUnit (R.chartJacobian Y (EuclideanSpace.equiv (Fin N) ℝ x))) :
    (R.smoothScalarChartWord Y p g (i :: w) ∘ EuclideanSpace.equiv (Fin N) ℝ) x =
      fderiv ℝ (R.smoothScalarChartWord Y p g w ∘ EuclideanSpace.equiv (Fin N) ℝ) x
        (R.chartField Y i x) := by
  let e := EuclideanSpace.equiv (Fin N) ℝ
  have hfd := (hasFDerivAt_of_hasDerivAt_update
    (D := fun j s => ∑ a, R.chartCoeff Y s j a • R.smoothScalarChartWord Y p g (a :: w) s)
    (fun j s => hasDerivAt_smoothScalarChartWord Y p g w s j)
    (fun j => continuous_finsetSum _ fun a _ =>
      (continuous_chartCoeff Y j a).smul (continuous_smoothScalarChartWord Y p g (a :: w)))
    (e x)).comp x (e : EuclideanSpace ℝ (Fin N) →L[ℝ] (Fin N → ℝ)).hasFDerivAt
  rw [hfd.fderiv, ContinuousLinearMap.comp_apply]
  have hz : ∀ a, ∑ j, R.chartCoeff Y (e x) j a * e (R.chartField Y i x) j =
      (Pi.single i (1 : ℝ) : Fin N → ℝ) a :=
    fun a => by rw [← chartJacobian_apply, chartJacobian_chartField Y hx i]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, mul_comm (e (R.chartField Y i x) _), hz, Pi.single_apply,
    ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Function.comp_apply]
  rfl

private theorem analyticAt_smoothScalarChartWord_nil (Y : Module.Basis (Fin N) ℝ R.lieAlgebra)
    (p : S) (g : G) {m : ℕ} {c : ℕ → ℂ} (hc : c m ≠ 0)
    (hrel : ∑ j ∈ Finset.range (m + 1),
      c j • (R.laplacian R.smoothScalarRightLieAction Y ^ j) p = 0) :
    AnalyticAt ℝ (fun s => (p : G → ℂ) (g * R.productChart Y s)) 0 := by
  let e := EuclideanSpace.equiv (Fin N) ℝ
  let U := {x : EuclideanSpace ℝ (Fin N) | IsUnit (R.chartJacobian Y (e x))}
  have hU : IsOpen U := Units.isOpen.preimage ((continuous_chartJacobian Y).comp e.continuous)
  have h0 : (0 : EuclideanSpace ℝ (Fin N)) ∈ U := by
    show IsUnit (R.chartJacobian Y (e 0))
    rw [map_zero, chartJacobian_zero]
    exact isUnit_one
  have hsm := contDiff_of_hasDerivAt_update (c := fun j a s => R.chartCoeff Y s j a)
    (σ := fun w a => a :: w)
    (fun j a => AnalyticOnNhd.contDiff fun s _ => R.analyticAt_chartCoeff Y j a s)
    (continuous_smoothScalarChartWord Y p g)
    (fun w j s => hasDerivAt_smoothScalarChartWord Y p g w s j) []
  have hΔ : R.laplacian R.smoothScalarRightLieAction Y =
      ∑ a, derivR (Y a) * derivR (Y a) := by
    simp only [laplacian, R.smoothScalarRightLieAction_real]
  have hann (s : Fin N → ℝ) :
      ∑ j ∈ Finset.range (m + 1),
        c j * ∑ i : Fin j → Fin N, R.smoothScalarChartWord Y p g (squareWord i) s = 0 := by
    have h := congrArg (fun q : S => (q : G → ℂ) (g * R.productChart Y s)) hrel
    rw [hΔ] at h
    simpa only [sum_mul_self_pow_eq_sum_squareWord, LinearMap.sum_apply, Submodule.coe_sum,
      Submodule.coe_smul, Submodule.coe_zero, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul, smoothScalarChartWord] using h
  have ha := analyticOnNhd_of_squareSum_polynomial hU
    (fun i => analyticOnNhd_chartField Y i) (fun x hx ξ hξ => chartField_span Y hx ξ hξ)
    (fun w => R.smoothScalarChartWord Y p g w ∘ e)
    (hsm.comp e.contDiff).contDiffOn
    (fun i w x hx => smoothScalarChartWord_cons_eq_fderiv Y p g i w hx) m c hc
    (fun x _ => hann (e x))
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, e.apply_symm_apply,
    smoothScalarChartWord, List.map_nil, List.prod_nil, Module.End.one_apply] using
    (ha 0 h0).comp_of_eq
      ((e.symm : (Fin N → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N)).analyticAt 0) (map_zero _)

/-- A polynomial equation in the chart Laplacian implies real analyticity in
every finite-dimensional linear family of exponential coordinates. -/
theorem analyticAt_smoothScalar_mul_exp_of_laplacian (Y : Module.Basis (Fin N) ℝ R.lieAlgebra)
    (p : S) (g : G) {m : ℕ} {c : ℕ → ℂ} (hc : c m ≠ 0)
    (hrel : ∑ j ∈ Finset.range (m + 1),
      c j • (R.laplacian R.smoothScalarRightLieAction Y ^ j) p = 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : E →ₗ[ℝ] R.lieAlgebra) :
    AnalyticAt ℝ (fun t : E => (p : G → ℂ) (g * R.exp (L t))) 0 := by
  obtain ⟨ψ, hψa, hψ0, hψ⟩ := R.exists_analyticAt_productChart_inverse Y
  let C : E →L[ℝ] (Fin N → ℝ) := (Y.equivFun.toLinearMap ∘ₗ L).toContinuousLinearMap
  have hA := analyticAt_smoothScalarChartWord_nil Y p g hc hrel
  have hcomp := hA.comp_of_eq (hψa.comp_of_eq (C.analyticAt 0) (map_zero C))
    (by simpa only [Function.comp_apply, map_zero] using hψ0)
  refine hcomp.congr ?_
  have hT : Tendsto C (𝓝 0) (𝓝 0) := by simpa only [map_zero] using C.continuous.tendsto 0
  filter_upwards [hT.eventually hψ] with t ht
  change R.exp (∑ i, Y.equivFun (L t) i • Y i) = R.productChart Y (ψ (C t)) at ht
  rw [Y.sum_equivFun] at ht
  exact congrArg (fun z : G => (p : G → ℂ) (g * z)) ht.symm

end RealReductiveGroup

/-- Smooth centre-finite, compact-bifinite functions and their compact translates
are real analytic in every linear family of exponential coordinates. -/
theorem analyticAt_compactTranslate_mul_exp (hR : R.IsInnerType)
    (hf : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f)
    (hz : IsEnvelopingCenterFiniteFunction R f) (hK : IsKBifiniteFunction R f)
    (w : compactTranslateSpace R f) (g : G)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : E →ₗ[ℝ] R.lieAlgebra) :
    AnalyticAt ℝ (fun t : E => (w : G → ℂ) (g * R.exp (L t))) 0 := by
  obtain ⟨N, Y, s, hY, hs⟩ := R.exists_adapted_orthonormal_basis
  obtain ⟨m, c, hc, hrel⟩ := exists_poly_laplacian_compactTranslate hf hR hz hK Y hY s hs w
  exact RealReductiveGroup.analyticAt_smoothScalar_mul_exp_of_laplacian Y
    (compactTranslateSmoothInclusion hf w) g hc hrel L

end Langlands.RealReductive
