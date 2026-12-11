import Langlands.Representation.RealReductive.RegularFixedCartan

/-! # The Weyl discriminant index on the identity component -/

set_option autoImplicit false

noncomputable section

open Filter LinearMap Module Polynomial Set
open scoped Matrix Topology

namespace Langlands.RealReductive.RealReductiveGroup

open private exists_analytic_curve from
  Langlands.Geometry.Manifold.LinearLieGroup.AnalyticHaarNull
open private scaledAdjointDifference natTrailingDegree_charpoly_scaledAdjointDifference from
  Langlands.Representation.RealReductive.RegularFixedCartan

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

private theorem polynomial_eq_zero_on_identityComponent
    {p : A → ℝ} (hp : p ∈ polynomialFunctions A)
    (hsmall : ∀ X ∈ R.lieRegularSet, ∀ᶠ t : ℝ in 𝓝[≠] 0,
      p (R.toUnits (R.exp (t • X)) : A) = 0)
    {g : G} (hg : g ∈ connectedComponent (1 : G)) :
    p (R.toUnits g : A) = 0 := by
  have hexp : ∀ X : R.lieAlgebra, p (R.toUnits (R.exp X) : A) = 0 := by
    let f (X : R.lieAlgebra) : ℝ := p (R.toUnits (R.exp X) : A)
    have hf : Continuous f := (continuous_of_mem_polynomialFunctions hp).comp
      ((Units.continuous_val.comp R.isEmbedding.continuous).comp R.continuous_exp)
    suffices h : R.lieRegularSet ⊆ {X | f X = 0} by
      have h' := closure_minimal h (isClosed_eq hf continuous_const)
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
  have he := (analyticOnNhd_comp_of_mem_polynomialFunctions ha hp).eq_of_eventuallyEq
    analyticOnNhd_const hz
  simpa only [hc1, R.coe_rangeEquiv] using congrFun he 1

private theorem coeff_scaledAdjointDifference_eq_zero_of_lt_rank
    {j : ℕ} (hj : j < LieAlgebra.rank ℝ R.lieAlgebra)
    {g : G} (hg : g ∈ connectedComponent (1 : G)) :
    (scaledAdjointDifference R g).charpoly.coeff j = 0 := by
  let M := R.adjointDifferenceNumeratorMatrix
  let p := M.charpoly.coeff j
  have he (x : G) : p.val (R.toUnits x) = (scaledAdjointDifference R x).charpoly.coeff j := by
    let φ := polynomialFunctionEval (R.toUnits x : A)
    change φ (M.charpoly.coeff j) = _
    rw [← coeff_map, ← Matrix.charpoly_map]
    change (φ.mapMatrix M).charpoly.coeff j = _
    rw [R.adjointDifferenceNumeratorMatrix_eval, LinearMap.charpoly_toMatrix]
  have hsmall : ∀ X ∈ R.lieRegularSet, ∀ᶠ t : ℝ in 𝓝[≠] 0,
      p.val (R.toUnits (R.exp (t • X))) = 0 := by
    intro X hX
    filter_upwards [R.eventually_charpoly_adjointDifference_natTrailingDegree_eq_rank hX] with t ht
    rw [he]
    apply coeff_eq_zero_of_lt_natTrailingDegree
    rwa [natTrailingDegree_charpoly_scaledAdjointDifference, ht]
  exact (he g).symm.trans (R.polynomial_eq_zero_on_identityComponent p.property hsmall hg)

private theorem coeff_adjointDifference_eq_zero_of_lt_rank
    {j : ℕ} (hj : j < LieAlgebra.rank ℝ R.lieAlgebra)
    {g : G} (hg : g ∈ connectedComponent (1 : G)) :
    (R.adjointDifference g).charpoly.coeff j = 0 := by
  apply coeff_eq_zero_of_lt_natTrailingDegree
  by_contra! h
  have hk : (scaledAdjointDifference R g).charpoly.natTrailingDegree <
      LieAlgebra.rank ℝ R.lieAlgebra := by
    rw [natTrailingDegree_charpoly_scaledAdjointDifference]
    exact h.trans_lt hj
  exact (scaledAdjointDifference R g).charpoly_monic.ne_zero
    (trailingCoeff_eq_zero.mp (R.coeff_scaledAdjointDifference_eq_zero_of_lt_rank hk hg))

/-- The first discriminant coefficient occurring on the identity component is
the coefficient at the rank of the Lie algebra. -/
theorem weylDiscriminant_eq_coeff_adjointDifference_at_rank (g : G) :
    R.weylDiscriminant g =
      (R.adjointDifference g).charpoly.coeff (LieAlgebra.rank ℝ R.lieAlgebra) := by
  classical
  unfold weylDiscriminant
  rw [R.weylDiscriminantCoefficients_eq_coeff_charpoly_adjointDifference]
  congr 1
  apply (Nat.find_eq_iff _).mpr
  constructor
  · obtain ⟨X, hX⟩ := R.dense_lieRegularSet.nonempty
    obtain ⟨t, ht⟩ := (R.eventually_charpoly_adjointDifference_natTrailingDegree_eq_rank hX).exists
    refine ⟨R.exp (t • X), R.exp_mem_connectedComponent_one _, ?_⟩
    rw [R.weylDiscriminantCoefficients_eq_coeff_charpoly_adjointDifference, ← ht]
    exact mt trailingCoeff_eq_zero.mp
      (R.adjointDifference (R.exp (t • X))).charpoly_monic.ne_zero
  · rintro j hj ⟨x, hx, hne⟩
    rw [R.weylDiscriminantCoefficients_eq_coeff_charpoly_adjointDifference] at hne
    exact hne (R.coeff_adjointDifference_eq_zero_of_lt_rank hj hx)

end Langlands.RealReductive.RealReductiveGroup
