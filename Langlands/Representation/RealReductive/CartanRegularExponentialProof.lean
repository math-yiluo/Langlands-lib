import Langlands.Representation.RealReductive.CartanRegularExponentialStatement
import Langlands.Representation.RealReductive.RegularAdjointPolynomial

/-! # Proof of regularity along Cartan exponentials -/

noncomputable section

open Filter Polynomial Set
open scoped Topology

set_option autoImplicit false

namespace Langlands.RealReductive

open private exists_analytic_curve from Langlands.Geometry.Manifold.LinearLieGroup.AnalyticHaarNull
open private exists_discriminantCoefficientNumerator from Langlands.Representation.RealReductive.WeylDiscriminantPolynomial

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

private theorem polynomial_eq_zero_on_identityComponent {p : 𝔸 → ℝ}
    (hp : p ∈ polynomialFunctions 𝔸)
    (hsmall : ∀ X ∈ R.lieRegularSet, ∀ᶠ t : ℝ in 𝓝[≠] 0,
      p (R.toUnits (R.exp (t • X)) : 𝔸) = 0)
    {g : G} (hg : g ∈ connectedComponent (1 : G)) : p (R.toUnits g : 𝔸) = 0 := by
  have hexp : ∀ X : R.lieAlgebra, p (R.toUnits (R.exp X) : 𝔸) = 0 := by
    let f (X : R.lieAlgebra) : ℝ := p (R.toUnits (R.exp X) : 𝔸)
    have hf : Continuous f := (continuous_of_mem_polynomialFunctions hp).comp
      ((Units.continuous_val.comp R.isEmbedding.continuous).comp R.continuous_exp)
    have hclosed : IsClosed {X | f X = 0} := isClosed_eq hf continuous_const
    suffices h : R.lieRegularSet ⊆ {X | f X = 0} by
      have h' := closure_minimal h hclosed
      rw [R.dense_lieRegularSet.closure_eq] at h'
      exact fun X => h' (mem_univ X)
    intro X hX
    let c (t : ℝ) : 𝔸 := (R.toUnits (R.exp (t • X)) : 𝔸)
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
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, R.rangeEquiv.symm (c t) ∈ e.source := by
    apply (R.rangeEquiv.symm.continuous.comp hc).continuousAt
    apply e.open_source.mem_nhds
    change R.rangeEquiv.symm (c 0) ∈ e.source
    rw [hc0, map_one]
    exact ChartedSpace.mem_chart_source _
  have hz : ∀ᶠ t : ℝ in 𝓝 0, p (((c t : R.toUnits.range) : 𝔸ˣ) : 𝔸) = 0 := by
    filter_upwards [hnear] with t ht
    let x := R.rangeEquiv.symm (c t)
    have hx : x = R.exp (e x) := calc
      x = e.symm (e x) := (e.left_inv ht).symm
      _ = R.exp (e x) := by
        change (R.expChart 1).symm (e x) = _
        rw [R.expChart_symm_apply, one_mul]
    rw [← R.toUnits_rangeEquiv_symm (c t), show R.rangeEquiv.symm (c t) = x from rfl, hx]
    exact hexp _
  have ha : AnalyticOnNhd ℝ (fun t => (((c t : R.toUnits.range) : 𝔸ˣ) : 𝔸)) univ :=
    fun t _ => hca t
  have he := (analyticOnNhd_comp_of_mem_polynomialFunctions ha hp).eq_of_eventuallyEq
    analyticOnNhd_const hz
  simpa only [hc1, R.coe_rangeEquiv] using congrFun he 1

private theorem weylCoefficient_eq_zero_of_lt_rank {j : ℕ} (hj : j < LieAlgebra.rank ℝ R.lieAlgebra)
    {g : G} (hg : g ∈ connectedComponent (1 : G)) : R.weylDiscriminantCoefficients g j = 0 := by
  obtain ⟨p, hp⟩ := exists_discriminantCoefficientNumerator R j
  have h := polynomial_eq_zero_on_identityComponent R p.property (fun X hX => by
    filter_upwards [R.eventually_charpoly_adjointDifference_natTrailingDegree_eq_rank hX] with t ht
    rw [hp, R.weylDiscriminantCoefficients_eq_coeff_charpoly_adjointDifference,
      coeff_eq_zero_of_lt_natTrailingDegree (ht.symm ▸ hj), mul_zero]) hg
  rw [hp] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (leftDeterminantPolynomial_ne_zero _))

/-- The index of the Weyl discriminant is the Lie algebra rank, and small nonzero
exponentials of a regular Cartan direction are group regular. -/
theorem cartanRegularExponential : CartanRegularExponentialStatement R := by
  classical
  have hnonzero {X : R.lieAlgebra} (hX : X ∈ R.lieRegularSet) :
      ∀ᶠ t : ℝ in 𝓝[≠] 0,
        R.weylDiscriminantCoefficients (R.exp (t • X)) (LieAlgebra.rank ℝ R.lieAlgebra) ≠ 0 := by
    filter_upwards [R.eventually_charpoly_adjointDifference_natTrailingDegree_eq_rank hX] with t ht
    rw [R.weylDiscriminantCoefficients_eq_coeff_charpoly_adjointDifference, ← ht]
    exact mt trailingCoeff_eq_zero.mp
      (R.adjointDifference (R.exp (t • X))).charpoly_monic.ne_zero
  have hr (g : G) : R.weylDiscriminant g =
      R.weylDiscriminantCoefficients g (LieAlgebra.rank ℝ R.lieAlgebra) := by
    unfold RealReductiveGroup.weylDiscriminant
    congr 1
    apply (Nat.find_eq_iff _).mpr
    constructor
    · obtain ⟨X, hX⟩ := R.dense_lieRegularSet.nonempty
      obtain ⟨t, ht⟩ := (hnonzero hX).exists
      exact ⟨R.exp (t • X), R.exp_mem_connectedComponent_one _, ht⟩
    · rintro j hj ⟨x, hx, hne⟩
      exact hne (weylCoefficient_eq_zero_of_lt_rank R hj hx)
  refine ⟨hr, fun 𝔱 h𝔱 X hX => ?_⟩
  filter_upwards [hnonzero (R.mem_lieRegularSet_of_mem_cartanRegularElements h𝔱 hX)] with t ht
  simpa only [RealReductiveGroup.IsRegular, hr] using ht

end Langlands.RealReductive
