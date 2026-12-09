import Batteries.Tactic.OpenPrivate
import Langlands.Algebra.RegularTrace
import Langlands.Representation.RealReductive.CartanClosedOrbit
import Langlands.Representation.RealReductive.CartanMaximalAbelian
import Langlands.Representation.RealReductive.LieAlgebraJordan
import Langlands.Representation.RealReductive.RegularAdjointPolynomial

/-! # The fixed Cartan subalgebra of a regular element -/

noncomputable section

open Filter LinearMap Module Polynomial Set
open scoped Matrix Topology

set_option autoImplicit false

namespace Langlands.RealReductive

section Endomorphisms

variable {E : Type*} [AddCommGroup E] [Module ℝ E] (T : Module.End ℝ E)

private theorem maxGenEigenspace_zero_smul {a : ℝ} (ha : a ≠ 0) :
    (a • T).maxGenEigenspace 0 = T.maxGenEigenspace 0 := by
  ext x
  simp only [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero, _root_.smul_pow,
    LinearMap.smul_apply, smul_eq_zero, pow_ne_zero _ ha, false_or]

private theorem range_aeval_polynomialDivXPow_le_ker [FiniteDimensional ℝ E] {n : ℕ}
    (hc : IsCompl (LinearMap.range T) (ker T)) (hn : ∀ j < n, T.charpoly.coeff j = 0) :
    LinearMap.range (aeval T (polynomialDivXPow T.charpoly n)) ≤ ker T := by
  have h : T ^ n * aeval T (polynomialDivXPow T.charpoly n) = 0 := by
    calc
      T ^ n * aeval T (polynomialDivXPow T.charpoly n) =
          aeval T (X ^ n * polynomialDivXPow T.charpoly n) := by
        rw [map_mul, map_pow, aeval_X]
      _ = 0 := by rw [X_pow_mul_polynomialDivXPow _ hn, T.aeval_self_charpoly]
  rw [ker_eq_maxGenEigenspace_zero_of_isCompl T hc]
  rintro _ ⟨x, rfl⟩
  rw [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero]
  exact ⟨n, by rw [← Module.End.mul_apply, h, LinearMap.zero_apply]⟩

private theorem aeval_apply_of_mem_ker (p : ℝ[X]) {x : E} (hx : x ∈ ker T) :
    aeval T p x = p.coeff 0 • x := by
  conv_lhs => rw [← divX_mul_X_add p]
  simp only [map_add, map_mul, aeval_X, aeval_C, LinearMap.add_apply,
    Module.End.mul_apply, LinearMap.mem_ker.mp hx, map_zero, zero_add, Module.algebraMap_end_apply]

private theorem range_eq_ker_and_isCompl_of_mul_aeval_eq_zero [FiniteDimensional ℝ E]
    {p : ℝ[X]} (hp : p.coeff 0 ≠ 0) (h : T * aeval T p = 0) :
    LinearMap.range (aeval T p) = ker T ∧ IsCompl (LinearMap.range T) (ker T) := by
  have hk (x : E) : aeval T p x ∈ ker T := by
    rw [LinearMap.mem_ker, ← Module.End.mul_apply, h, LinearMap.zero_apply]
  constructor
  · apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact hk x
    · intro x hx
      refine ⟨(p.coeff 0)⁻¹ • x, ?_⟩
      rw [map_smul, aeval_apply_of_mem_ker T p hx, smul_smul, inv_mul_cancel₀ hp, one_smul]
  · apply (Submodule.isCompl_iff_disjoint _ _ T.finrank_range_add_finrank_ker.ge).2
    rw [Submodule.disjoint_def]
    rintro _ ⟨x, rfl⟩ hx
    have hcomm : Commute T (aeval T p) := by
      simpa only [aeval_X] using (Commute.all (X : ℝ[X]) p).map (aeval T)
    have hz : aeval T p (T x) = 0 := by
      rw [← Module.End.mul_apply, ← hcomm.eq, h, LinearMap.zero_apply]
    rw [aeval_apply_of_mem_ker T p hx, smul_eq_zero] at hz
    exact hz.resolve_left hp

end Endomorphisms

namespace RealReductiveGroup

open private eq_zero_of_lieAlgebraTraceForm_eq_zero from Langlands.Representation.RealReductive.CartanTraceForm
open private lmul_ambientJordanSemisimplePart isNilpotent_sub_ambientJordanSemisimplePart from Langlands.Representation.RealReductive.LieAlgebraJordan
open private isSemisimple_ad_of_separable_aeval_eq_zero isCompl_range_ker_of_isSemisimple from Langlands.Representation.RealReductive.CartanClosedOrbit

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

local notation "ι" => Fin (finrank ℝ R.lieAlgebra)
local notation "b" => Module.finBasis ℝ R.lieAlgebra
local notation "r" => LieAlgebra.rank ℝ R.lieAlgebra
local notation "d" => leftDeterminantPolynomial (A := A)
local notation "S" => polynomialFunctions A
private abbrev scaledAdjointDifference (g : G) : Module.End ℝ R.lieAlgebra :=
  (d).val (R.toUnits g) • R.adjointDifference g

/-- Evaluate the scaled adjoint characteristic polynomial with its first `rank`
coefficients removed at the scaled adjoint difference. -/
def adjointFixedSpaceMap (g : G) : Module.End ℝ R.lieAlgebra :=
  aeval (R.scaledAdjointDifference g) (polynomialDivXPow (R.scaledAdjointDifference g).charpoly r)

private theorem ker_scaledAdjointDifference (g : G) : ker (R.scaledAdjointDifference g) = (R.fixedSubalgebra g).toSubmodule := by
  rw [LinearMap.ker_smul _ _ (leftDeterminantPolynomial_ne_zero (R.toUnits g)),
    R.ker_adjointDifference]

private theorem natTrailingDegree_charpoly_scaledAdjointDifference (g : G) :
    (R.scaledAdjointDifference g).charpoly.natTrailingDegree = (R.adjointDifference g).charpoly.natTrailingDegree := by
  rw [← LinearMap.finrank_maxGenEigenspace_zero_eq, ← LinearMap.finrank_maxGenEigenspace_zero_eq,
    maxGenEigenspace_zero_smul _ (leftDeterminantPolynomial_ne_zero (R.toUnits g))]

private theorem coeff_charpoly_scaledAd_eq_zero (hR : R.IsConnectedRealPoints) {j : ℕ} (hj : j < r)
    (g : G) : (R.scaledAdjointDifference g).charpoly.coeff j = 0 := by
  let M := R.adjointDifferenceNumeratorMatrix
  let p := M.charpoly.coeff j
  have he (x : G) : p.val (R.toUnits x) = (R.scaledAdjointDifference x).charpoly.coeff j := by
    let φ := polynomialFunctionEval (R.toUnits x : A)
    change φ (M.charpoly.coeff j) = _
    rw [← coeff_map, ← Matrix.charpoly_map]
    change (φ.mapMatrix M).charpoly.coeff j = _
    rw [R.adjointDifferenceNumeratorMatrix_eval, LinearMap.charpoly_toMatrix]
  rw [← he]
  apply R.polynomial_eq_zero_of_eventually_exp_smul_lieRegular hR p.property
  intro X hX
  filter_upwards [R.eventually_charpoly_adjointDifference_natTrailingDegree_eq_rank hX] with t ht
  rw [he]
  apply coeff_eq_zero_of_lt_natTrailingDegree
  rwa [R.natTrailingDegree_charpoly_scaledAdjointDifference, ht]

private theorem rank_le_natTrailingDegree_charpoly_adjointDifference (hR : R.IsConnectedRealPoints)
    (g : G) : r ≤ (R.adjointDifference g).charpoly.natTrailingDegree := by
  rw [← R.natTrailingDegree_charpoly_scaledAdjointDifference]
  by_contra! h
  exact (mt trailingCoeff_eq_zero.mp (R.scaledAdjointDifference g).charpoly_monic.ne_zero)
    (R.coeff_charpoly_scaledAd_eq_zero hR h g)

/-- The first coefficient occurring on the identity component is the one at the Lie algebra rank. -/
theorem weylDiscriminant_eq_coeff_charpoly_adjointDifference_rank
    (hR : R.IsConnectedRealPoints) (g : G) :
    R.weylDiscriminant g = (R.adjointDifference g).charpoly.coeff r := by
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
  · rintro j hj ⟨x, _, hx⟩
    rw [R.weylDiscriminantCoefficients_eq_coeff_charpoly_adjointDifference] at hx
    exact hx (coeff_eq_zero_of_lt_natTrailingDegree
      (hj.trans_le (R.rank_le_natTrailingDegree_charpoly_adjointDifference hR x)))

private theorem eventually_range_adjointFixedSpaceMap_le_fixedSubalgebra
    {X : R.lieAlgebra} (hX : X ∈ R.lieRegularSet) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0,
      LinearMap.range (R.adjointFixedSpaceMap (R.exp (t • X))) ≤ (LieSubalgebra.engel ℝ X).toSubmodule := by
  filter_upwards [R.eventually_fixedSubalgebra_exp_smul_of_mem_lieRegularSet hX,
    R.eventually_charpoly_adjointDifference_natTrailingDegree_eq_rank hX] with t ht hr
  let x := R.exp (t • X)
  have hker : ker (R.scaledAdjointDifference x) = (LieSubalgebra.engel ℝ X).toSubmodule := by
    rw [R.ker_scaledAdjointDifference, ht.1]
  rw [← hker]
  apply range_aeval_polynomialDivXPow_le_ker
  · rw [LinearMap.range_smul _ _ (leftDeterminantPolynomial_ne_zero (R.toUnits x)),
      LinearMap.ker_smul _ _ (leftDeterminantPolynomial_ne_zero (R.toUnits x))]
    exact ht.2
  · intro j hj
    apply coeff_eq_zero_of_lt_natTrailingDegree
    rwa [R.natTrailingDegree_charpoly_scaledAdjointDifference, hr]

private theorem scaledAd_mul_adjointFixedSpaceMap_eq_zero (hR : R.IsConnectedRealPoints)
    (g : G) : R.scaledAdjointDifference g * R.adjointFixedSpaceMap g = 0 := by
  let P := R.adjointDifferenceNumeratorMatrix * R.fixedSpaceNumeratorMatrix
  let e := LinearMap.toMatrixAlgEquiv b
  have he (x : G) : (polynomialFunctionEval (R.toUnits x : A)).mapMatrix P =
      e (R.scaledAdjointDifference x * R.adjointFixedSpaceMap x) := by
    rw [map_mul, R.adjointDifferenceNumeratorMatrix_eval, R.fixedSpaceNumeratorMatrix_eval]
    exact (map_mul e _ _).symm
  apply e.injective
  rw [map_zero, ← he]
  ext i j
  apply R.polynomial_eq_zero_of_eventually_exp_smul_lieRegular hR (P i j).property
  intro X hX
  filter_upwards [R.eventually_range_adjointFixedSpaceMap_le_fixedSubalgebra hX,
    R.eventually_fixedSubalgebra_exp_smul_of_mem_lieRegularSet hX] with t ht hfixed
  let x := R.exp (t • X)
  have hz : R.scaledAdjointDifference x * R.adjointFixedSpaceMap x = 0 := by
    rw [← hfixed.1, ← R.ker_scaledAdjointDifference] at ht
    apply LinearMap.ext
    intro Y
    exact LinearMap.mem_ker.mp (ht (mem_range_self _ Y))
  have hp := he x
  rw [hz, map_zero] at hp
  exact congrArg (fun M : Matrix ι ι ℝ => M i j) hp

private theorem natTrailingDegree_charpoly_adjointDifference_of_isRegular
    (hR : R.IsConnectedRealPoints) {g : G} (hg : R.IsRegular g) :
    (R.adjointDifference g).charpoly.natTrailingDegree = r := by
  apply le_antisymm _ (R.rank_le_natTrailingDegree_charpoly_adjointDifference hR g)
  apply natTrailingDegree_le_of_ne_zero
  rwa [← R.weylDiscriminant_eq_coeff_charpoly_adjointDifference_rank hR]

private theorem range_adjointFixedSpaceMap_and_isCompl (hR : R.IsConnectedRealPoints)
    {g : G} (hg : R.IsRegular g) :
    LinearMap.range (R.adjointFixedSpaceMap g) = (R.fixedSubalgebra g).toSubmodule ∧
      IsCompl (LinearMap.range (R.adjointDifference g)) (ker (R.adjointDifference g)) := by
  have hr := R.natTrailingDegree_charpoly_adjointDifference_of_isRegular hR hg
  have hp : (polynomialDivXPow (R.scaledAdjointDifference g).charpoly r).coeff 0 ≠ 0 := by
    rw [coeff_polynomialDivXPow, zero_add, ← hr, ← R.natTrailingDegree_charpoly_scaledAdjointDifference]
    exact mt trailingCoeff_eq_zero.mp (R.scaledAdjointDifference g).charpoly_monic.ne_zero
  have h := range_eq_ker_and_isCompl_of_mul_aeval_eq_zero (R.scaledAdjointDifference g) hp
    (R.scaledAd_mul_adjointFixedSpaceMap_eq_zero hR g)
  refine ⟨h.1.trans (R.ker_scaledAdjointDifference g), ?_⟩
  simpa only [LinearMap.range_smul _ _ (leftDeterminantPolynomial_ne_zero (R.toUnits g)),
    LinearMap.ker_smul _ _ (leftDeterminantPolynomial_ne_zero (R.toUnits g))] using h.2

private def adjointFixedPolynomialVector (X : R.lieAlgebra) : ι → S :=
  R.fixedSpaceNumeratorMatrix *ᵥ fun j => algebraMap ℝ S ((b).repr X j)

private theorem adjointFixedPolynomialVector_eval (g : G) (X : R.lieAlgebra) :
    (fun i => (R.adjointFixedPolynomialVector X i).val (R.toUnits g)) =
      ⇑((b).repr (R.adjointFixedSpaceMap g X)) := by
  let φ := polynomialFunctionEval (R.toUnits g : A)
  funext i
  change φ ((R.fixedSpaceNumeratorMatrix *ᵥ
      fun j => algebraMap ℝ S ((b).repr X j)) i) = _
  rw [φ.map_mulVec]
  change (φ.mapMatrix R.fixedSpaceNumeratorMatrix *ᵥ (b).repr X) i = _
  rw [R.fixedSpaceNumeratorMatrix_eval]
  exact congrFun (LinearMap.toMatrix_mulVec_repr b b _ X) i

private theorem coord_lie (X Y : R.lieAlgebra) (i : ι) :
    (b).repr ⁅X, Y⁆ i = ∑ j : ι, ∑ k : ι,
      (b).repr X j * ((b).repr Y k * (b).repr ⁅b j, b k⁆ i) := by
  have h : ⁅X, Y⁆ = ∑ j : ι, ∑ k : ι,
        (b).repr X j • ((b).repr Y k • ⁅b j, b k⁆) := by
    calc
      ⁅X, Y⁆ = ⁅∑ j : ι, (b).repr X j • b j, ∑ k : ι, (b).repr Y k • b k⁆ := by
        rw [(b).sum_repr, (b).sum_repr]
      _ = _ := by
        simp only [sum_lie_sum, smul_lie, lie_smul]
        exact Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => smul_comm ((b).repr Y k) ((b).repr X j) _
  change (b).coord i ⁅X, Y⁆ = _
  simp only [h, map_sum, map_smul, smul_eq_mul, Basis.coord_apply]

private theorem lie_adjointFixedSpaceMap_eq_zero (hR : R.IsConnectedRealPoints)
    (g : G) (X Y : R.lieAlgebra) : ⁅R.adjointFixedSpaceMap g X, R.adjointFixedSpaceMap g Y⁆ = 0 := by
  apply (b).repr.injective
  apply Finsupp.ext
  intro i
  let P : S := ∑ j : ι, ∑ k : ι, R.adjointFixedPolynomialVector X j *
    (R.adjointFixedPolynomialVector Y k * algebraMap ℝ S ((b).repr ⁅b j, b k⁆ i))
  have he (x : G) : P.val (R.toUnits x) =
      (b).repr ⁅R.adjointFixedSpaceMap x X, R.adjointFixedSpaceMap x Y⁆ i := by
    let φ := polynomialFunctionEval (R.toUnits x : A)
    change φ (∑ j : ι, ∑ k : ι, R.adjointFixedPolynomialVector X j *
      (R.adjointFixedPolynomialVector Y k * algebraMap ℝ S ((b).repr ⁅b j, b k⁆ i))) = _
    rw [R.coord_lie]
    simp only [map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have hX := congrFun (R.adjointFixedPolynomialVector_eval x X) j
    have hY := congrFun (R.adjointFixedPolynomialVector_eval x Y) k
    change φ (R.adjointFixedPolynomialVector X j) = _ at hX
    change φ (R.adjointFixedPolynomialVector Y k) = _ at hY
    rw [hX, hY]
    rfl
  rw [map_zero, Finsupp.zero_apply, ← he]
  apply R.polynomial_eq_zero_of_eventually_exp_smul_lieRegular hR P.property
  intro U hU
  filter_upwards [R.eventually_range_adjointFixedSpaceMap_le_fixedSubalgebra hU] with t ht
  rw [he]
  have hcartan := R.isCartanSubalgebra_engel_of_mem_lieRegularSet hU
  have hX := ht (LinearMap.mem_range_self _ X)
  have hY := ht (LinearMap.mem_range_self _ Y)
  have hc := R.commute_of_mem_cartan hcartan hX hY
  have hz : ⁅R.adjointFixedSpaceMap (R.exp (t • U)) X,
      R.adjointFixedSpaceMap (R.exp (t • U)) Y⁆ = 0 :=
    Subtype.ext (sub_eq_zero.mpr hc.eq)
  rw [hz, map_zero, Finsupp.zero_apply]

/-- The fixed Lie algebra of a regular element is abelian. -/
theorem lie_eq_zero_of_mem_fixedSubalgebra_of_isRegular (hR : R.IsConnectedRealPoints)
    {g : G} (hg : R.IsRegular g) {X Y : R.lieAlgebra}
    (hX : X ∈ R.fixedSubalgebra g) (hY : Y ∈ R.fixedSubalgebra g) : ⁅X, Y⁆ = 0 := by
  have h := (R.range_adjointFixedSpaceMap_and_isCompl hR hg).1
  change X ∈ (R.fixedSubalgebra g).toSubmodule at hX
  change Y ∈ (R.fixedSubalgebra g).toSubmodule at hY
  rw [← h] at hX hY
  obtain ⟨U, rfl⟩ := LinearMap.mem_range.mp hX
  obtain ⟨V, rfl⟩ := LinearMap.mem_range.mp hY
  exact R.lie_adjointFixedSpaceMap_eq_zero hR g U V

/-- At a regular element, the kernel and range of the adjoint difference complement
one another. -/
theorem isCompl_range_ker_adjointDifference_of_isRegular (hR : R.IsConnectedRealPoints)
    {g : G} (hg : R.IsRegular g) :
    IsCompl (LinearMap.range (R.adjointDifference g)) (ker (R.adjointDifference g)) :=
  (R.range_adjointFixedSpaceMap_and_isCompl hR hg).2

private theorem traceForm_adjointDifference_eq_zero {g : G} {X : R.lieAlgebra}
    (hX : X ∈ R.fixedSubalgebra g) (Y : R.lieAlgebra) :
    R.lieAlgebraTraceForm X (R.adjointDifference g Y) = 0 := by
  change R.lieAlgebraTraceForm X (R.adjoint g Y - Y) = 0
  rw [map_sub, sub_eq_zero, R.lieAlgebraTraceForm_apply, R.lieAlgebraTraceForm_apply,
    R.coe_adjoint_apply]
  let a := R.toUnits g
  let tr := Langlands.Algebra.regularTrace ℝ A
  have ha : Commute (a : A) (X : A) :=
    (R.adjoint_eq_self_iff_commute g X).mp (R.mem_fixedSubalgebra.mp hX)
  change tr ((X : A) * ((a : A) * (Y : A) * (↑a⁻¹ : A))) = tr ((X : A) * (Y : A))
  calc
    _ = tr (((a : A) * ((X : A) * (Y : A))) * (↑a⁻¹ : A)) := by
      simp only [← mul_assoc, ← ha.eq]
    _ = _ := by
      rw [Langlands.Algebra.regularTrace_mul_comm ℝ A _ (↑a⁻¹ : A), ← mul_assoc,
        ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

private theorem eq_zero_of_fixedSubalgebra_trace_eq_zero {g : G} {X : R.lieAlgebra}
    (hc : IsCompl (LinearMap.range (R.adjointDifference g)) (ker (R.adjointDifference g)))
    (hX : X ∈ R.fixedSubalgebra g)
    (hz : ∀ Y ∈ R.fixedSubalgebra g, R.lieAlgebraTraceForm X Y = 0) : X = 0 := by
  apply eq_zero_of_lieAlgebraTraceForm_eq_zero R
  intro Y
  have hY : Y ∈ LinearMap.range (R.adjointDifference g) ⊔ ker (R.adjointDifference g) :=
    hc.sup_eq_top.symm ▸ Submodule.mem_top
  obtain ⟨_, ⟨U, rfl⟩, V, hV, rfl⟩ := Submodule.mem_sup.mp hY
  rw [R.ker_adjointDifference] at hV
  rw [map_add, R.traceForm_adjointDifference_eq_zero hX, hz V hV, add_zero]

private theorem isSemisimple_lmul_of_mem_fixedSubalgebra (hR : R.IsConnectedRealPoints)
    {g : G} (hg : R.IsRegular g) {X : R.lieAlgebra} (hX : X ∈ R.fixedSubalgebra g) :
    (Algebra.lmul ℝ A (X : A)).IsSemisimple := by
  let Z : R.lieAlgebra := ⟨ambientJordanSemisimplePart (X : A),
    R.ambientJordanSemisimplePart_mem_lieAlgebra X⟩
  let N := X - Z
  have hZ : Z ∈ R.fixedSubalgebra g := by
    apply R.mem_fixedSubalgebra.mpr
    apply (R.adjoint_eq_self_iff_commute g Z).mpr
    exact Algebra.commute_of_mem_adjoin_singleton_of_commute
      (ambientJordanSemisimplePart_mem_adjoin (X : A))
      ((R.adjoint_eq_self_iff_commute g X).mp (R.mem_fixedSubalgebra.mp hX))
  have hN : N ∈ R.fixedSubalgebra g := (R.fixedSubalgebra g).sub_mem hX hZ
  have hn : IsNilpotent (N : A) := isNilpotent_sub_ambientJordanSemisimplePart (X : A)
  have hNz : N = 0 := by
    apply R.eq_zero_of_fixedSubalgebra_trace_eq_zero
      (R.isCompl_range_ker_adjointDifference_of_isRegular hR hg) hN
    intro Y hY
    have hc : Commute (N : A) (Y : A) :=
      sub_eq_zero.mp (congrArg (fun U : R.lieAlgebra => (U : A))
        (R.lie_eq_zero_of_mem_fixedSubalgebra_of_isRegular hR hg hN hY))
    rw [R.lieAlgebraTraceForm_apply, regularTrace_apply]
    exact isNilpotent_iff_eq_zero.mp (LinearMap.isNilpotent_trace_of_isNilpotent
      ((LinearMap.isNilpotent_mulLeft_iff ℝ _).mpr (hc.isNilpotent_mul_right hn)))
  have he : X = Z := sub_eq_zero.mp hNz
  rw [he]
  change (Algebra.lmul ℝ A (ambientJordanSemisimplePart (X : A))).IsSemisimple
  rw [lmul_ambientJordanSemisimplePart]
  exact (Langlands.LinearAlgebra.jordanSemisimplePart_properties
    (Algebra.lmul ℝ A (X : A))).2.2.1

/-- In a group with connected real points, a regular element fixes a Cartan subalgebra. -/
theorem isCartanSubalgebra_fixedSubalgebra_of_isRegular (hR : R.IsConnectedRealPoints)
    {g : G} (hg : R.IsRegular g) : R.IsCartanSubalgebra (R.fixedSubalgebra g) := by
  apply R.isCartanSubalgebra_of_finrank_eq_rank_of_lie_lie_eq_zero
  · intro X hX Y hY
    exact R.lie_eq_zero_of_mem_fixedSubalgebra_of_isRegular hR hg hX hY
  · intro X hX Y hY
    let f := LieAlgebra.ad ℝ R.lieAlgebra X
    have hS := R.isSemisimple_lmul_of_mem_fixedSubalgebra hR hg hX
    have ha : f.IsSemisimple := by
      apply isSemisimple_ad_of_separable_aeval_eq_zero R X
        (PerfectField.separable_iff_squarefree.mpr hS.minpoly_squarefree)
      apply Algebra.lmul_injective (R := ℝ) (A := A)
      rw [← aeval_algHom_apply, map_zero]
      exact minpoly.aeval _ _
    have hc := isCompl_range_ker_of_isSemisimple f ha
    exact Submodule.disjoint_def.mp hc.disjoint (f Y) (LinearMap.mem_range_self f Y)
      (LinearMap.mem_ker.mpr hY)
  · have hc := R.isCompl_range_ker_adjointDifference_of_isRegular hR hg
    change finrank ℝ (R.fixedSubalgebra g).toSubmodule = r
    rw [← R.ker_adjointDifference, ker_eq_maxGenEigenspace_zero_of_isCompl _ hc,
      LinearMap.finrank_maxGenEigenspace_zero_eq,
      R.natTrailingDegree_charpoly_adjointDifference_of_isRegular hR hg]

end RealReductiveGroup

end Langlands.RealReductive
