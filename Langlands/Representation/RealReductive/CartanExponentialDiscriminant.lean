import Langlands.Representation.RealReductive.CartanRegularExponentialProof

/-! # The Weyl discriminant on a Cartan subalgebra -/

noncomputable section

open Filter Module Polynomial Set
open scoped Topology

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {h : LieSubalgebra ℝ R.lieAlgebra}

/-- Every Cartan subalgebra contains a vector whose exponential is regular with fixed Lie
subalgebra equal to the given Cartan subalgebra. -/
theorem exists_regular_exp_fixedSubalgebra_eq_cartan (hh : R.IsCartanSubalgebra h) :
    ∃ Y ∈ h, R.IsRegular (R.exp Y) ∧ R.fixedSubalgebra (R.exp Y) = h := by
  obtain ⟨X, hX⟩ := R.cartanRegularElements_nonempty hh
  have hr := R.mem_lieRegularSet_of_mem_cartanRegularElements hh hX
  obtain ⟨t, hreg, hfix⟩ :=
    (((cartanRegularExponential R).2 h hh X hX).and
      (R.eventually_fixedSubalgebra_exp_smul_of_mem_lieRegularSet hr)).exists
  exact ⟨t • X, h.smul_mem t hX.1, hreg, hfix.1.trans hX.2⟩

/-- The Weyl discriminant is the coefficient at the dimension of any Cartan subalgebra.
Its nonvanishing locus under the exponential is open and dense in that subalgebra. -/
theorem weylDiscriminant_cartanExponential (hh : R.IsCartanSubalgebra h) :
    IsLeast {j : ℕ | ∃ g ∈ connectedComponent (1 : G),
      R.weylDiscriminantCoefficients g j ≠ 0} (finrank ℝ h) ∧
      IsOpen {Y : h | R.IsRegular (R.exp Y)} ∧ Dense {Y : h | R.IsRegular (R.exp Y)} := by
  refine ⟨?_, R.isOpen_regularSet.preimage
    (R.continuous_exp.comp continuous_subtype_val), ?_⟩
  · classical
    obtain ⟨X, hX⟩ := R.cartanRegularElements_nonempty hh
    have hr := R.mem_lieRegularSet_of_mem_cartanRegularElements hh hX
    obtain ⟨s, hs⟩ := (R.eventually_charpoly_adjointDifference_natTrailingDegree_eq_rank hr).exists
    let g := R.exp (s • X)
    have hdim : (R.adjointDifference g).charpoly.natTrailingDegree = finrank ℝ h :=
      hs.trans (R.finrank_cartan_eq_rank hh).symm
    have hAt : R.weylDiscriminantCoefficients g (finrank ℝ h) ≠ 0 := by
      rw [R.weylDiscriminantCoefficients_eq_coeff_charpoly_adjointDifference, ← hdim]
      exact mt trailingCoeff_eq_zero.mp (R.adjointDifference g).charpoly_monic.ne_zero
    have hreg : R.weylDiscriminant g ≠ 0 := by
      rw [(cartanRegularExponential R).1 g, ← R.finrank_cartan_eq_rank hh]
      exact hAt
    refine ⟨⟨g, R.exp_mem_connectedComponent_one _, hAt⟩, ?_⟩
    intro j hj
    unfold weylDiscriminant at hreg
    rw [R.weylDiscriminantCoefficients_eq_coeff_charpoly_adjointDifference] at hreg
    rw [← hdim]
    exact (natTrailingDegree_le_of_ne_zero hreg).trans (Nat.find_min' _ hj)
  obtain ⟨Y, hY, hYr, _⟩ := R.exists_regular_exp_fixedSubalgebra_eq_cartan hh
  let f (Z : h) := R.weylDiscriminantNumerator.val (R.toUnits (R.exp Z))
  let i : h →ₗ[ℝ] A := R.lieAlgebra.toSubmodule.subtype.comp h.toSubmodule.subtype
  have hi : AnalyticOnNhd ℝ (fun Z : h => (R.toUnits (R.exp Z) : A)) univ := by
    intro Z _
    rw [show (fun W : h => (R.toUnits (R.exp W) : A)) = fun W => NormedSpace.exp (i W) from
      funext fun _ => R.coe_toUnits_exp _]
    exact (NormedSpace.exp_analytic _).comp (i.toContinuousLinearMap.analyticAt _)
  have ha : AnalyticOnNhd ℝ f univ :=
    analyticOnNhd_comp_of_mem_polynomialFunctions hi R.weylDiscriminantNumerator.property
  rw [dense_iff_inter_open]
  intro U hU hUne
  by_contra h
  obtain ⟨Z, hZ⟩ := hUne
  have he : f =ᶠ[𝓝 Z] fun _ => 0 := by
    filter_upwards [hU.mem_nhds hZ] with W hW
    by_contra hn
    exact h ⟨W, hW, (R.isRegular_iff_weylDiscriminantNumerator_ne_zero _).mpr hn⟩
  have hz := congrFun (ha.eq_of_eventuallyEq analyticOnNhd_const he) ⟨Y, hY⟩
  exact (R.isRegular_iff_weylDiscriminantNumerator_ne_zero _).mp hYr hz

end Langlands.RealReductive.RealReductiveGroup
