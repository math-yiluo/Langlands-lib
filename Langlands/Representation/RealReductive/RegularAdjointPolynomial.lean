import Batteries.Tactic.OpenPrivate
import Langlands.Geometry.Manifold.LinearLieGroup.AnalyticHaarNull
import Langlands.Representation.RealReductive.AdjointNumeratorMatrix
import Langlands.Representation.RealReductive.CartanExponentialRegularity
import Langlands.Representation.RealReductive.PolynomialFunctionsAnalytic

/-! # Polynomial identities for the fixed algebra at regular elements -/

noncomputable section

open Filter LinearMap Module Polynomial Set
open scoped Matrix Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

section AnalyticContinuation

open private exists_analytic_curve from Langlands.Geometry.Manifold.LinearLieGroup.AnalyticHaarNull

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

/-- Polynomial identities that hold at small nonzero exponentials of every Lie regular element
hold throughout the group when it has connected real points. -/
theorem polynomial_eq_zero_of_eventually_exp_smul_lieRegular (hR : R.IsConnectedRealPoints)
    {p : A → ℝ} (hp : p ∈ polynomialFunctions A)
    (hsmall : ∀ X ∈ R.lieRegularSet, ∀ᶠ t : ℝ in 𝓝[≠] 0,
      p (R.toUnits (R.exp (t • X)) : A) = 0) :
    ∀ g : G, p (R.toUnits g : A) = 0 := by
  have hexp : ∀ X : R.lieAlgebra, p (R.toUnits (R.exp X) : A) = 0 := by
    let f (X : R.lieAlgebra) : ℝ := p (R.toUnits (R.exp X) : A)
    have hf : Continuous f := (continuous_of_mem_polynomialFunctions hp).comp
      ((Units.continuous_val.comp R.isEmbedding.continuous).comp R.continuous_exp)
    have hclosed : IsClosed {X | f X = 0} := isClosed_eq hf continuous_const
    suffices h : R.lieRegularSet ⊆ {X | f X = 0} by
      have h' := closure_minimal h hclosed
      rw [R.dense_lieRegularSet.closure_eq] at h'
      exact fun X => h' (mem_univ X)
    intro X hX
    let c (t : ℝ) : A := (R.toUnits (R.exp (t • X)) : A)
    have hc : AnalyticOnNhd ℝ c univ := by
      intro t _
      simp only [c, R.coe_toUnits_exp, SetLike.val_smul]
      exact (NormedSpace.exp_analytic _).comp (analyticAt_id.smul analyticAt_const)
    have he := (analyticOnNhd_comp_of_mem_polynomialFunctions hc hp).eq_of_frequently_eq
      analyticOnNhd_const (hsmall X hX).frequently
    change f X = 0
    simpa only [c, one_smul] using congrFun he 1
  apply R.polynomial_eq_zero_of_eq_zero_on_connectedComponent hR hp 1
  intro g hg
  have hgr : R.rangeEquiv g ∈ connectedComponent (1 : R.toUnits.range) := by
    have h := R.rangeEquiv.continuous.image_connectedComponent_subset 1
      (mem_image_of_mem R.rangeEquiv hg)
    change R.rangeEquiv g ∈ connectedComponent (R.rangeEquiv 1) at h
    simpa only [map_one] using h
  obtain ⟨c, hc, hc0, hc1, hca⟩ :=
    exists_analytic_curve R.isExpLieAlgebra (R.rangeEquiv g) hgr
  let e := R.expChart 1
  let := R.expChartedSpace
  have he : (1 : G) ∈ e.source := ChartedSpace.mem_chart_source _
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, R.rangeEquiv.symm (c t) ∈ e.source := by
    apply (R.rangeEquiv.symm.continuous.comp hc).continuousAt
    apply e.open_source.mem_nhds
    change R.rangeEquiv.symm (c 0) ∈ e.source
    simpa only [hc0, map_one] using he
  have hz : ∀ᶠ t : ℝ in 𝓝 0, p (((c t : R.toUnits.range) : Aˣ) : A) = 0 := by
    filter_upwards [hnear] with t ht
    let x := R.rangeEquiv.symm (c t)
    have hx : x = R.exp (e x) := calc
      x = e.symm (e x) := (e.left_inv ht).symm
      _ = R.exp (e x) := by
        change (R.expChart 1).symm (e x) = _
        rw [R.expChart_symm_apply, one_mul]
    rw [← R.toUnits_rangeEquiv_symm (c t), show R.rangeEquiv.symm (c t) = x from rfl, hx]
    exact hexp _
  have ha : AnalyticOnNhd ℝ (fun t => (((c t : R.toUnits.range) : Aˣ) : A)) univ :=
    fun t _ => hca t
  have h := (analyticOnNhd_comp_of_mem_polynomialFunctions ha hp).eq_of_eventuallyEq
    analyticOnNhd_const hz
  simpa only [hc1, R.coe_rangeEquiv] using congrFun h 1

end AnalyticContinuation

local notation "ι" => Fin (finrank ℝ R.lieAlgebra)
local notation "S" => polynomialFunctions A
local notation "b" => Module.finBasis ℝ R.lieAlgebra
local notation "r" => LieAlgebra.rank ℝ R.lieAlgebra
local notation "d" => leftDeterminantPolynomial (A := A)

/-- A polynomial matrix for the adjoint endomorphism minus the identity, with the
denominator cleared by the determinant of left multiplication. -/
def adjointDifferenceNumeratorMatrix : Matrix ι ι S :=
  R.adjointNumeratorMatrix - Matrix.diagonal (fun _ => d)

theorem adjointDifferenceNumeratorMatrix_eval (g : G) :
    (polynomialFunctionEval (R.toUnits g : A)).mapMatrix R.adjointDifferenceNumeratorMatrix =
      LinearMap.toMatrix b b ((d).val (R.toUnits g) • R.adjointDifference g) := by
  let φ := polynomialFunctionEval (R.toUnits g : A)
  rw [adjointDifferenceNumeratorMatrix, map_sub, R.adjointNumeratorMatrix_eval]
  rw [show φ.mapMatrix (Matrix.diagonal (fun _ : ι => d)) =
    (d).val (R.toUnits g) • (1 : Matrix ι ι ℝ) from by
      ext i j
      by_cases h : i = j <;> simp [RingHom.mapMatrix_apply, h, φ]]
  rw [← smul_sub, map_smul, adjointDifference, map_sub, LinearMap.toMatrix_one]

/-- The polynomial matrix obtained by shifting each characteristic coefficient at degree
`j + r` to degree `j`, then evaluating the resulting polynomial at the scaled adjoint
difference. This is exact division by `X ^ r` when all coefficients below `r` vanish. -/
def fixedSpaceNumeratorMatrix : Matrix ι ι S :=
  let M := R.adjointDifferenceNumeratorMatrix
  aeval M (polynomialDivXPow M.charpoly r)

theorem fixedSpaceNumeratorMatrix_eval (g : G) :
    let T := (d).val (R.toUnits g) • R.adjointDifference g
    (polynomialFunctionEval (R.toUnits g : A)).mapMatrix R.fixedSpaceNumeratorMatrix =
      LinearMap.toMatrix b b (aeval T (polynomialDivXPow T.charpoly r)) := by
  let T := (d).val (R.toUnits g) • R.adjointDifference g
  let φ := polynomialFunctionEval (R.toUnits g : A)
  let e := LinearMap.toMatrixAlgEquiv b
  change φ.mapMatrix (aeval R.adjointDifferenceNumeratorMatrix _) = e (aeval T _)
  rw [Polynomial.map_aeval_eq_aeval_map (φ := φ), map_polynomialDivXPow, ← Matrix.charpoly_map]
  · let N := φ.mapMatrix R.adjointDifferenceNumeratorMatrix
    change aeval N (polynomialDivXPow N.charpoly r) =
      e (aeval T (polynomialDivXPow T.charpoly r))
    have hN : N = LinearMap.toMatrix b b T := R.adjointDifferenceNumeratorMatrix_eval g
    rw [hN, LinearMap.charpoly_toMatrix]
    exact Polynomial.aeval_algHom_apply e.toAlgHom T _
  · ext a i j
    by_cases h : i = j <;> simp [RingHom.mapMatrix_apply, Matrix.algebraMap_matrix_apply, h]

end Langlands.RealReductive.RealReductiveGroup
