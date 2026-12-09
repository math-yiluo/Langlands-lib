import Langlands.Representation.RealReductive.CompactCartan
import Langlands.Representation.RealReductive.AdjointFixedSpaceNearOne
import Langlands.Representation.RealReductive.CartanDimension
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-! # The Weyl discriminant coefficients of small Cartan exponentials -/

noncomputable section

set_option autoImplicit false

open Filter LinearMap Module Polynomial Set
open scoped Topology

universe u v

namespace Langlands.RealReductive

section Polynomials

variable {S S' : Type*} [Semiring S] [Semiring S']

/-- Shift the coefficients down by `r`, discarding the terms of degree less than `r`. -/
def polynomialDivXPow (p : S[X]) (r : ℕ) : S[X] :=
  (divX^[r]) p

theorem coeff_polynomialDivXPow (p : S[X]) (r j : ℕ) :
    (polynomialDivXPow p r).coeff j = p.coeff (j + r) := by
  induction r generalizing j with
  | zero => simp [polynomialDivXPow]
  | succ r ih =>
    change (divX^[r + 1] p).coeff j = p.coeff (j + (r + 1))
    rw [Function.iterate_succ_apply', coeff_divX, ← polynomialDivXPow, ih]
    congr 1
    omega

theorem map_polynomialDivXPow (φ : S →+* S') (p : S[X]) (r : ℕ) :
    (polynomialDivXPow p r).map φ = polynomialDivXPow (p.map φ) r := by
  ext j
  simp only [coeff_map, coeff_polynomialDivXPow]

theorem X_pow_mul_polynomialDivXPow (p : S[X]) {r : ℕ}
    (h : ∀ j < r, p.coeff j = 0) : X ^ r * polynomialDivXPow p r = p := by
  ext j
  rw [coeff_X_pow_mul']
  split_ifs with hj
  · rw [coeff_polynomialDivXPow, Nat.sub_add_cancel hj]
  · exact (h j (Nat.lt_of_not_ge hj)).symm

end Polynomials

section Endomorphisms

variable {E : Type*} [AddCommGroup E] [Module ℝ E] (T : Module.End ℝ E)

/-- The kernel and generalized zero eigenspace coincide when the kernel and range split. -/
theorem ker_eq_maxGenEigenspace_zero_of_isCompl
    (hc : IsCompl (LinearMap.range T) (ker T)) : ker T = T.maxGenEigenspace 0 := by
  apply le_antisymm
  · intro y hy
    rw [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero]
    exact ⟨1, by simpa only [pow_one] using mem_ker.mp hy⟩
  · intro y hy
    rw [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero] at hy
    obtain ⟨n, hn⟩ := hy
    induction n generalizing y with
    | zero =>
      have hy : y = 0 := by simpa only [pow_zero, Module.End.one_apply] using hn
      exact hy ▸ Submodule.zero_mem _
    | succ n ih =>
      have hk : T y ∈ ker T := ih (y := T y) (by rwa [← Module.End.mul_apply, ← pow_succ])
      exact mem_ker.mpr (Submodule.disjoint_def.mp hc.disjoint _ ⟨y, rfl⟩ hk)

/-- If the generalized zero eigenspace is the kernel, the range complements the kernel. -/
theorem isCompl_range_ker_of_ker_eq_maxGenEigenspace_zero [FiniteDimensional ℝ E]
    (hk : ker T = T.maxGenEigenspace 0) : IsCompl (LinearMap.range T) (ker T) := by
  apply (Submodule.isCompl_iff_disjoint _ _ T.finrank_range_add_finrank_ker.ge).2
  rw [Submodule.disjoint_def]
  rintro _ ⟨y, rfl⟩ hy
  have hy' : y ∈ T.maxGenEigenspace 0 := by
    rw [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero]
    exact ⟨2, by rw [pow_two, Module.End.mul_apply]; exact mem_ker.mp hy⟩
  exact mem_ker.mp (hk ▸ hy')

end Endomorphisms

namespace RealReductiveGroup

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra

/-- The Weyl discriminant coefficients are the characteristic coefficients of `Ad(g) − 1`. -/
theorem weylDiscriminantCoefficients_eq_coeff_charpoly_adjointDifference (g : G) (j : ℕ) :
    R.weylDiscriminantCoefficients g j = (R.adjointDifference g).charpoly.coeff j := by
  rw [weylDiscriminantCoefficients, adjointDifference,
    ← LinearMap.charpoly_sub_smul, one_smul]

/-- A Lie regular element has a Cartan Engel subalgebra. -/
theorem isCartanSubalgebra_engel_of_mem_lieRegularSet {X : R.lieAlgebra}
    (hX : X ∈ R.lieRegularSet) : R.IsCartanSubalgebra (LieSubalgebra.engel ℝ X) := by
  let E := LieSubalgebra.engel ℝ X
  refine ⟨?_, LieSubalgebra.normalizer_engel _ _⟩
  apply LieSubalgebra.isNilpotent_of_forall_le_engel
  intro Y hY
  let S : {LieSubalgebra.engel ℝ Z | Z ∈ E} := ⟨E, X, LieSubalgebra.self_mem_engel _ _, rfl⟩
  suffices h : IsBot S from @h ⟨LieSubalgebra.engel ℝ Y, Y, hY, rfl⟩
  apply LieAlgebra.engel_isBot_of_isMin
    (Cardinal.natCast_le_aleph0.trans (Cardinal.aleph0_le_mk ℝ)) E S le_rfl
  rintro ⟨_, Z, hZ, rfl⟩ hZE
  have hr : finrank ℝ E = LieAlgebra.rank ℝ R.lieAlgebra :=
    (LieAlgebra.isRegular_iff_finrank_engel_eq_rank ℝ X).mp hX
  have hdim := hr.trans_le (LieAlgebra.rank_le_finrank_engel ℝ Z)
  exact (LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_le hZE hdim)).ge

/-- The group exponential takes its values in the identity component. -/
theorem exp_mem_connectedComponent_one (X : R.lieAlgebra) :
    R.exp X ∈ connectedComponent (1 : G) :=
  R.exp_mem_connectedComponentOfOne X

/-- For sufficiently small nonzero multiples of a Lie regular element, its exponential
has fixed subalgebra equal to the Engel Cartan and complementary adjoint range. -/
theorem eventually_fixedSubalgebra_exp_smul_of_mem_lieRegularSet {X : R.lieAlgebra}
    (hX : X ∈ R.lieRegularSet) : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      R.fixedSubalgebra (R.exp (t • X)) = LieSubalgebra.engel ℝ X ∧
      IsCompl (LinearMap.range (R.adjointDifference (R.exp (t • X))))
        (ker (R.adjointDifference (R.exp (t • X)))) := by
  let h := LieSubalgebra.engel ℝ X
  have hh := R.isCartanSubalgebra_engel_of_mem_lieRegularSet hX
  have hX' : X ∈ R.cartanRegularElements h := ⟨LieSubalgebra.self_mem_engel _ _, rfl⟩
  have hk := R.ker_ad_eq_of_mem_cartanRegularElements hh hX'
  have hc := R.isCompl_range_ad_of_mem_cartanRegularElements hh hX'
  have hc' : IsCompl (LinearMap.range (LieAlgebra.ad ℝ R.lieAlgebra X))
      (ker (LieAlgebra.ad ℝ R.lieAlgebra X)) := hk.symm ▸ hc
  filter_upwards [R.eventually_ker_range_adjointDifference_exp_smul X hc'] with t ht
  refine ⟨LieSubalgebra.toSubmodule_injective ?_, ?_⟩
  · rw [← R.ker_adjointDifference, ht.1, hk]
  · rwa [ht.2, ht.1]

/-- At small nonzero exponentials of a Lie regular element, the first nonzero Weyl
coefficient has index equal to the Lie algebra rank. -/
theorem eventually_charpoly_adjointDifference_natTrailingDegree_eq_rank {X : R.lieAlgebra}
    (hX : X ∈ R.lieRegularSet) : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      (R.adjointDifference (R.exp (t • X))).charpoly.natTrailingDegree =
        LieAlgebra.rank ℝ R.lieAlgebra := by
  filter_upwards [R.eventually_fixedSubalgebra_exp_smul_of_mem_lieRegularSet hX] with t ht
  rw [← LinearMap.finrank_maxGenEigenspace_zero_eq,
    ← ker_eq_maxGenEigenspace_zero_of_isCompl _ ht.2, R.ker_adjointDifference, ht.1]
  exact R.finrank_cartan_eq_rank (R.isCartanSubalgebra_engel_of_mem_lieRegularSet hX)

end RealReductiveGroup

end Langlands.RealReductive
