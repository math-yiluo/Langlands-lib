import Langlands.Representation.Archimedean.CoverProductExpChart
import Langlands.Representation.RealReductive.KFiniteAnalytic

/-! # Analyticity of scalar coefficients in lifted exponential coordinates -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000

noncomputable section

open Function Langlands.Archimedean Langlands.LinearLieGroup Set
open scoped ContDiff TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G)
  {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
  (Y : Module.Basis (Fin n) ℝ R.lieAlgebra) (C : E → V →ₗ[ℂ] ℂ) (g : E)

/-- A scalar coefficient in the lifted exponential coordinates centered at `g`. -/
def coverChartCoefficient (s : Fin n → ℝ) : V →ₗ[ℂ] ℂ :=
  C (g * R.coverProductChart p Y s)

variable {p} (hp : IsFiniteCentralCover p)
  (D : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
  (hC : ∀ v, Continuous (fun x => C x v))
  (hD : ∀ x (v : V) (X : R.lieAlgebra),
    HasDerivAt (fun t : ℝ => C (x * R.coverExp p (t • X)) v)
      (C x (D (1 ⊗ₜ[ℝ] X) v)) 0)

local notation "F" => R.coverChartCoefficient p Y C g
local notation "dY" => fun i => D ((1 : ℂ) ⊗ₜ[ℝ] Y i)

include hp

include hC in
theorem continuous_coverChartCoefficient (v : V) :
    Continuous (fun s => F s v) :=
  (hC v).comp (continuous_const.mul (R.continuous_coverProductChart p hp Y))

include hD in
/-- The partials in the lifted product chart use the base group's adjoint
coordinates and the infinitesimal action on the vector. -/
theorem hasDerivAt_coverChartCoefficient_update (v : V) (s : Fin n → ℝ) (j : Fin n) :
    HasDerivAt (fun t => F (Function.update s j t) v)
      (∑ i, R.chartCoeff Y s j i • F s (dY i v)) (s j) := by
  let X := R.adjoint (R.chartTail Y s j)⁻¹ (Y j)
  have h := hD (g * R.coverProductChart p Y s) v X
  rw [← sub_self (s j)] at h
  have hX : D (1 ⊗ₜ[ℝ] X) = ∑ i, (R.chartCoeff Y s j i : ℂ) • dY i := by
    rw [show (1 : ℂ) ⊗ₜ[ℝ] X = (1 : ℂ) ⊗ₜ[ℝ] (∑ i, R.chartCoeff Y s j i • Y i) by
      rw [← R.adjoint_chartTail_eq_sum]]
    exact dπ_one_tmul_sum D (fun i => R.chartCoeff Y s j i) Y
  have hval : F s (D (1 ⊗ₜ[ℝ] X) v) = ∑ i, R.chartCoeff Y s j i • F s (dY i v) := by
    simp only [hX, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul,
      smul_eq_mul, Complex.real_smul]
  rw [← hval]
  simpa only [coverChartCoefficient, R.coverProductChart_update p hp, mul_assoc, comp_def, X]
    using h.comp_sub_const (s j) (s j)

include hC hD in
theorem contDiff_coverChartCoefficient (v : V) :
    ContDiff ℝ ∞ (fun s => F s v) :=
  Langlands.Analysis.contDiff_of_hasDerivAt_update (c := fun j i s => R.chartCoeff Y s j i)
    (σ := fun v i => dY i v)
    (fun j i => AnalyticOnNhd.contDiff fun s _ => R.analyticAt_chartCoeff Y j i s)
    (R.continuous_coverChartCoefficient Y C g hp hC)
    (fun v j s => R.hasDerivAt_coverChartCoefficient_update Y C g hp D hD v s j) v

include hC hD in
theorem hasFDerivAt_coverChartCoefficient (v : V) (s : Fin n → ℝ) :
    HasFDerivAt (fun t => F t v)
      (∑ j, (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ).smulRight
        (∑ i, R.chartCoeff Y s j i • F s (dY i v))) s :=
  Langlands.Analysis.hasFDerivAt_of_hasDerivAt_update
    (D := fun j s => ∑ i, R.chartCoeff Y s j i • F s (dY i v))
    (fun j s => R.hasDerivAt_coverChartCoefficient_update Y C g hp D hD v s j)
    (fun j => continuous_finsetSum _ fun i _ =>
      (R.continuous_chartCoeff Y j i).smul (R.continuous_coverChartCoefficient Y C g hp hC _)) s

local notation "e" => EuclideanSpace.equiv (Fin n) ℝ

include hC hD in
/-- In the invertible region of the chart Jacobian, differentiation along
the corresponding vector field acts by the basis Lie direction. -/
theorem coverChartCoefficient_lie_eq_fderiv (v : V) (i : Fin n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : IsUnit (R.chartJacobian Y (e x))) :
    F (e x) (dY i v) = fderiv ℝ (fun y => F (e y) v) x (R.chartField Y i x) := by
  have h := (R.hasFDerivAt_coverChartCoefficient Y C g hp D hC hD v (e x)).comp x
    (e : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)).hasFDerivAt
  change F (e x) (dY i v) = fderiv ℝ ((fun s => F s v) ∘ e) x (R.chartField Y i x)
  rw [h.fderiv, ContinuousLinearMap.comp_apply]
  have hz := chartJacobian_chartField Y hx i
  have hz' : ∀ a, ∑ j, R.chartCoeff Y (e x) j a * e (R.chartField Y i x) j =
      (Pi.single i (1 : ℝ) : Fin n → ℝ) a :=
    fun a => by rw [← chartJacobian_apply, hz]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, mul_comm (e (R.chartField Y i x) _), hz', Pi.single_apply,
    ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

set_option maxHeartbeats 650000 in
include hC hD in
/-- A polynomial relation for the sum of squares of the basis directions
makes the corresponding scalar coefficient analytic at the chart origin. -/
theorem analyticAt_coverChartCoefficient (v : V) {m : ℕ} {c : ℕ → ℂ}
    (hc : c m ≠ 0) (hrel : ∑ j ∈ Finset.range (m + 1), c j • (R.laplacian D Y ^ j) v = 0) :
    AnalyticAt ℝ (fun s => F s v) 0 := by
  let S := {x : EuclideanSpace ℝ (Fin n) | IsUnit (R.chartJacobian Y (e x))}
  have hS : IsOpen S := Units.isOpen.preimage ((R.continuous_chartJacobian Y).comp (e).continuous)
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ S := by
    show IsUnit (R.chartJacobian Y (e 0))
    rw [map_zero, R.chartJacobian_zero]
    exact isUnit_one
  let word (w : List (Fin n)) : V := (w.map dY).prod v
  let coeff (w : List (Fin n)) (x : EuclideanSpace ℝ (Fin n)) : ℂ := F (e x) (word w)
  have hsmooth : ContDiff ℝ ∞ (coeff []) :=
    (R.contDiff_coverChartCoefficient Y C g hp D hC hD (word [])).comp (e).contDiff
  have hword (i : Fin n) (w : List (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ S) :
      coeff (i :: w) x = fderiv ℝ (coeff w) x (R.chartField Y i x) :=
    R.coverChartCoefficient_lie_eq_fderiv Y C g hp D hC hD (word w) i hx
  have hsum (j : ℕ) :
      ∑ i : Fin j → Fin n, word (Langlands.Analysis.squareWord i) = (R.laplacian D Y ^ j) v := by
    rw [show R.laplacian D Y = ∑ i, dY i * dY i from rfl,
      Langlands.Analysis.sum_mul_self_pow_eq_sum_squareWord, LinearMap.sum_apply]
  have hann (x : EuclideanSpace ℝ (Fin n)) :
      ∑ j ∈ Finset.range (m + 1), c j * ∑ i : Fin j → Fin n,
        coeff (Langlands.Analysis.squareWord i) x = 0 := by
    calc
      _ = ∑ j ∈ Finset.range (m + 1), c j • F (e x) ((R.laplacian D Y ^ j) v) := by
        simp only [coeff, ← map_sum, hsum, smul_eq_mul]
      _ = F (e x) (∑ j ∈ Finset.range (m + 1), c j • (R.laplacian D Y ^ j) v) := by
        simp only [map_sum, map_smul]
      _ = 0 := by rw [hrel, map_zero]
  have hA := Langlands.Analysis.analyticOnNhd_of_squareSum_polynomial hS
    (fun i => R.analyticOnNhd_chartField Y i) (fun x hx ξ hξ => R.chartField_span Y hx ξ hξ)
    coeff hsmooth.contDiffOn hword m c hc (fun x _ => hann x) 0 h0
  have h := AnalyticAt.comp_of_eq hA
    (((e).symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)).analyticAt 0) (map_zero _)
  simpa only [coeff, word, List.map_nil, List.prod_nil, Module.End.one_apply, comp_def,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using h

end Langlands.RealReductive.RealReductiveGroup
