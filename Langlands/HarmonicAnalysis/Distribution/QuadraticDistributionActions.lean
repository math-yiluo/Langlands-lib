import Langlands.HarmonicAnalysis.Distribution.CoordinatesOnDistributionTests
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Quadratic actions on distributions

The quadratic multiplier, the constant-coefficient operator with reciprocals of
the diagonal weights, and Euler differentiation shifted by half the dimension
satisfy the `sl₂` commutation identities for nonzero weights.
-/

noncomputable section

open Module TopologicalSpace
open scoped ContDiff Distributions

namespace Langlands.HarmonicAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Opens E} {ι : Type*} [Fintype ι]

local notation "Tests" => 𝓓(Ω, ℝ)
local notation "TestOperators" => (Tests →L[ℝ] Tests)
local notation "Distr" => 𝓓'(Ω, ℂ)
local notation "D[" v "]" => directionalDerivativeOnTests (Ω := Ω) v
local notation "M[" l "]" => linearMultiplierOnTests (Ω := Ω) l

attribute [local instance] LieRing.ofAssociativeRing

/-- Transpose a real continuous test operator to complex-valued distributions. -/
def distributionTestAction : TestOperators →ₗ[ℝ] End ℂ Distr where
  toFun T :=
    { toFun D := D.comp T
      map_add' D U := by apply DFunLike.ext; intro f; rfl
      map_smul' c D := by apply DFunLike.ext; intro f; rfl }
  map_add' S T := by
    ext D f
    change D (S f + T f) = D (S f) + D (T f)
    exact map_add D _ _
  map_smul' c T := by
    ext D f
    change D (c • T f) = c • D (T f)
    exact map_smul D _ _

@[simp]
theorem distributionTestAction_apply (T : TestOperators) (D : Distr) (f : Tests) :
    distributionTestAction T D f = D (T f) := rfl

theorem distributionTestAction_one :
    distributionTestAction (Ω := Ω) 1 = 1 := by
  ext D f
  rfl

theorem distributionTestAction_lie (S T : TestOperators) :
    distributionTestAction ⁅S, T⁆ = ⁅distributionTestAction T, distributionTestAction S⁆ := by
  ext D f
  change D (S (T f) - T (S f)) = D (S (T f)) - D (T (S f))
  exact map_sub D _ _

theorem isVanishingOn_distributionTestAction (T : TestOperators)
    (hT : ∀ f : Tests, tsupport (T f) ⊆ tsupport f) {D : Distr} {s : Set E}
    (hD : Distribution.IsVanishingOn D s) :
    Distribution.IsVanishingOn (distributionTestAction T D) s :=
  fun f hf => hD _ ((hT f).trans hf)

variable [FiniteDimensional ℝ E]

/-- Multiplication by the quadratic form with diagonal entries `w` in `b`. -/
def quadraticMultiplierOnTests (b : Basis ι ℝ E) (w : ι → ℝ) : TestOperators :=
  ∑ i, w i • M[(b.coord i).toContinuousLinearMap] ^ 2

/-- Second-order differentiation in the basis directions with reciprocal
diagonal weights. Each zero weight contributes zero. -/
def quadraticDifferentialOnTests (b : Basis ι ℝ E) (w : ι → ℝ) : TestOperators :=
  ∑ i, (w i)⁻¹ • D[b i] ^ 2

/-- The transpose of multiplication by negative one quarter of the diagonal
quadratic form. -/
def quadraticRaisingDistributionAction (b : Basis ι ℝ E) (w : ι → ℝ) : End ℂ Distr :=
  distributionTestAction ((-1 / 4 : ℝ) • quadraticMultiplierOnTests b w)

/-- The transpose of the second-order test operator with reciprocal weights. -/
def quadraticLoweringDistributionAction (b : Basis ι ℝ E) (w : ι → ℝ) : End ℂ Distr :=
  distributionTestAction (quadraticDifferentialOnTests b w)

private def shiftedEulerOnTests : TestOperators :=
  vectorFieldDivergenceTest (ContinuousLinearMap.id ℝ E).contDiff.contDiffOn +
    ((finrank ℝ E : ℝ) / 2) • 1

/-- The Cartan action is Euler differentiation shifted by half the dimension. -/
def shiftedEulerDistributionAction : End ℂ Distr :=
  distributionTestAction shiftedEulerOnTests

theorem shiftedEulerDistributionAction_eq :
    shiftedEulerDistributionAction (Ω := Ω) =
      eulerDistributionAction + ((finrank ℝ E : ℝ) / 2) • 1 := by
  rw [shiftedEulerDistributionAction, shiftedEulerOnTests, map_add, map_smul,
    distributionTestAction_one]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem tsupport_sum_smul_sq_subset (c : ι → ℝ) (T : ι → TestOperators)
    (hT : ∀ i (f : Tests), tsupport (T i f) ⊆ tsupport f) (f : Tests) :
    tsupport ((∑ i, c i • T i ^ 2) f) ⊆ tsupport f := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra hx'
  apply hx
  simp only [sum_apply, smul_apply, pow_two, mul_apply_eq_comp]
  apply Finset.sum_eq_zero
  intro i _
  have hi : x ∉ tsupport (T i (T i f)) :=
    fun h => hx' ((hT i _).trans (hT i _) h)
  rw [image_eq_zero_of_notMem_tsupport hi, smul_zero]

theorem tsupport_quadraticMultiplierOnTests_subset (b : Basis ι ℝ E) (w : ι → ℝ)
    (f : Tests) : tsupport (quadraticMultiplierOnTests b w f) ⊆ tsupport f :=
  tsupport_sum_smul_sq_subset w (fun i => M[(b.coord i).toContinuousLinearMap])
    (fun i => tsupport_linearMultiplierOnTests_subset (b.coord i).toContinuousLinearMap) f

omit [FiniteDimensional ℝ E] in
theorem tsupport_quadraticDifferentialOnTests_subset (b : Basis ι ℝ E) (w : ι → ℝ)
    (f : Tests) : tsupport (quadraticDifferentialOnTests b w f) ⊆ tsupport f :=
  tsupport_sum_smul_sq_subset (fun i => (w i)⁻¹) (fun i => D[b i])
    (fun i => tsupport_directionalDerivativeOnTests_subset (b i)) f

section Commutator

variable {R : Type*} [Ring R]

private theorem commutator_mul_left (a b c : R) :
    ⁅a * b, c⁆ = a * ⁅b, c⁆ + ⁅a, c⁆ * b := by
  simp only [Ring.lie_def]
  noncomm_ring

private theorem commutator_mul_right (a b c : R) :
    ⁅a, b * c⁆ = ⁅a, b⁆ * c + b * ⁅a, c⁆ := by
  simp only [Ring.lie_def]
  noncomm_ring

private theorem commutator_sq_sq (a b : R) (h : ⁅a, b⁆ = 1) :
    ⁅a ^ 2, b ^ 2⁆ = 4 • (b * a) + 2 • 1 := by
  have hab : a * b = b * a + 1 := sub_eq_iff_eq_add'.mp h
  simp only [pow_two, commutator_mul_left, commutator_mul_right, h, one_mul, mul_one,
    add_mul, mul_add, hab]
  abel

end Commutator

private theorem quadratic_test_commutator (b : Basis ι ℝ E) (w : ι → ℝ)
    (hw : ∀ i, w i ≠ 0) :
    ⁅quadraticDifferentialOnTests (Ω := Ω) b w,
        (-1 / 4 : ℝ) • quadraticMultiplierOnTests (Ω := Ω) b w⁆ = shiftedEulerOnTests := by
  classical
  let d (i : ι) := D[b i]
  let m (i : ι) := M[(b.coord i).toContinuousLinearMap]
  have hcoord (i j : ι) : ⁅d i, m j⁆ = (if i = j then 1 else 0 : ℝ) • 1 := by
    rw [Ring.lie_def, directionalDerivativeOnTests_mul_linearMultiplierOnTests, add_sub_cancel_left]
    simp [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  have hsum (i : ι) :
      (∑ j, w j • ((w i)⁻¹ • ⁅d i ^ 2, m j ^ 2⁆)) = 4 • (m i * d i) + 2 • 1 := by
    rw [Finset.sum_eq_single i]
    · rw [smul_smul, mul_inv_cancel₀ (hw i), one_smul]
      apply commutator_sq_sq
      simp [hcoord]
    · intro j _ hji
      have h : Commute (d i) (m j) := by
        apply sub_eq_zero.mp
        simpa [Ring.lie_def, Ne.symm hji] using hcoord i j
      simp [Ring.lie_def, (h.pow_pow 2 2).eq]
    · simp
  rw [lie_smul, quadraticDifferentialOnTests, quadraticMultiplierOnTests, sum_lie_sum]
  simp only [smul_lie, lie_smul]
  change (-1 / 4 : ℝ) • (∑ i, ∑ j, w j • ((w i)⁻¹ • ⁅d i ^ 2, m j ^ 2⁆)) = _
  simp_rw [hsum]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [shiftedEulerOnTests, vectorFieldDivergenceTest_linear_eq_sum b,
    ContinuousLinearMap.coe_id, LinearMap.trace_id, Finset.sum_const,
    Finset.card_univ, ← Module.finrank_eq_card_basis b]
  simp only [ContinuousLinearMap.comp_id, ← Nat.cast_smul_eq_nsmul ℝ]
  module

private theorem shiftedEulerOnTests_lie_multiplier (b : Basis ι ℝ E) (w : ι → ℝ) :
    ⁅shiftedEulerOnTests (Ω := Ω), quadraticMultiplierOnTests (Ω := Ω) b w⁆ =
      (-2 : ℝ) • quadraticMultiplierOnTests b w := by
  let T := vectorFieldDivergenceTest (Ω := Ω)
    (ContinuousLinearMap.id ℝ E).contDiff.contDiffOn
  have h (ℓ : E →L[ℝ] ℝ) : ⁅T, M[ℓ]⁆ = -M[ℓ] := by
    dsimp only [T]
    rw [Ring.lie_def, vectorFieldDivergenceTest_linear_mul_linearMultiplierOnTests,
      ContinuousLinearMap.comp_id]
    abel
  rw [shiftedEulerOnTests, add_lie]
  have hc : ⁅((finrank ℝ E : ℝ) / 2) • (1 : TestOperators),
      quadraticMultiplierOnTests (Ω := Ω) b w⁆ = 0 := by
    rw [smul_lie, Ring.lie_def, one_mul, mul_one, sub_self, smul_zero]
  rw [hc, add_zero, quadraticMultiplierOnTests, lie_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lie_smul, pow_two, commutator_mul_right, h, neg_mul, mul_neg]
  module

private theorem shiftedEulerOnTests_lie_differential (b : Basis ι ℝ E) (w : ι → ℝ) :
    ⁅shiftedEulerOnTests (Ω := Ω), quadraticDifferentialOnTests (Ω := Ω) b w⁆ =
      (2 : ℝ) • quadraticDifferentialOnTests b w := by
  let T := vectorFieldDivergenceTest (Ω := Ω)
    (ContinuousLinearMap.id ℝ E).contDiff.contDiffOn
  have h (v : E) : ⁅T, D[v]⁆ = D[v] := by
    dsimp only [T]
    rw [Ring.lie_def, vectorFieldDivergenceTest_linear_mul_directionalDerivativeOnTests]
    simp
  rw [shiftedEulerOnTests, add_lie]
  have hc : ⁅((finrank ℝ E : ℝ) / 2) • (1 : TestOperators),
      quadraticDifferentialOnTests (Ω := Ω) b w⁆ = 0 := by
    rw [smul_lie, Ring.lie_def, one_mul, mul_one, sub_self, smul_zero]
  rw [hc, add_zero, quadraticDifferentialOnTests, lie_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lie_smul, pow_two, commutator_mul_right, h]
  module

/-- The raising and lowering commutator is the shifted Euler action. -/
theorem quadraticRaising_lie_lowering (b : Basis ι ℝ E) (w : ι → ℝ) (hw : ∀ i, w i ≠ 0) :
    ⁅quadraticRaisingDistributionAction (Ω := Ω) b w,
        quadraticLoweringDistributionAction (Ω := Ω) b w⁆ =
      shiftedEulerDistributionAction := by
  rw [quadraticRaisingDistributionAction, quadraticLoweringDistributionAction,
    ← distributionTestAction_lie, quadratic_test_commutator b w hw]
  rfl

/-- The raising action has Euler weight two. -/
theorem shiftedEuler_lie_quadraticRaising (b : Basis ι ℝ E) (w : ι → ℝ) :
    ⁅shiftedEulerDistributionAction (Ω := Ω), quadraticRaisingDistributionAction (Ω := Ω) b w⁆ =
      2 • quadraticRaisingDistributionAction b w := by
  rw [shiftedEulerDistributionAction, quadraticRaisingDistributionAction,
    ← distributionTestAction_lie, ← lie_skew, lie_smul, shiftedEulerOnTests_lie_multiplier]
  simp only [map_neg, map_smul, ← Nat.cast_smul_eq_nsmul ℝ]
  module

/-- The lowering action has Euler weight negative two. -/
theorem shiftedEuler_lie_quadraticLowering (b : Basis ι ℝ E) (w : ι → ℝ) :
    ⁅shiftedEulerDistributionAction (Ω := Ω), quadraticLoweringDistributionAction (Ω := Ω) b w⁆ =
      -(2 • quadraticLoweringDistributionAction b w) := by
  rw [shiftedEulerDistributionAction, quadraticLoweringDistributionAction,
    ← distributionTestAction_lie, ← lie_skew, shiftedEulerOnTests_lie_differential]
  simp only [map_neg, map_smul, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat]

end Langlands.HarmonicAnalysis
