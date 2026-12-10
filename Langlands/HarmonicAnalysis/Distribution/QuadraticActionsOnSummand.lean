import Langlands.HarmonicAnalysis.Distribution.QuadraticDistributionActions

/-!
# Quadratic distribution actions along a linear summand

A split pair of linear maps determines multipliers, derivatives and Euler dilation
along the summand. The shift in the Cartan action uses its dimension.
-/

noncomputable section

open Module TopologicalSpace
open scoped ContDiff Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.HarmonicAnalysis

variable {E S ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup S] [Module ℝ S] [Fintype ι] {Ω : Opens E}

local notation "Tests" => 𝓓(Ω, ℝ)
local notation "TestOperators" => (Tests →L[ℝ] Tests)
local notation "Distr" => 𝓓'(Ω, ℂ)
local notation "D[" v "]" => directionalDerivativeOnTests (Ω := Ω) v
local notation "M[" l "]" => linearMultiplierOnTests (Ω := Ω) l

attribute [local instance] LieRing.ofAssociativeRing

variable (incl : S →ₗ[ℝ] E) (proj : E →ₗ[ℝ] S) (b : Basis ι ℝ S) (w : ι → ℝ)

/-- The linear field that dilates the image of the inclusion and fixes the kernel
of the projection, when `proj.comp incl = 1`. -/
def summandEulerField : E →L[ℝ] E := LinearMap.toContinuousLinearMap (incl.comp proj)

/-- The summand coordinate pulled back along the projection. -/
def summandCoordinate (j : ι) : E →L[ℝ] ℝ := ((b.coord j).comp proj).toContinuousLinearMap

/-- Multiplication by the quadratic form evaluated on the projected variable. -/
def summandQuadraticMultiplierOnTests : TestOperators :=
  ∑ j, w j • M[summandCoordinate proj b j] ^ 2

/-- The quadratic differential operator in the included directions with
reciprocal weights. Each zero weight contributes zero. -/
def summandQuadraticDifferentialOnTests : TestOperators :=
  ∑ j, (w j)⁻¹ • D[incl (b j)] ^ 2

/-- The transpose of multiplication by minus a quarter of the summand quadratic form. -/
def summandQuadraticRaising (proj : E →ₗ[ℝ] S) (b : Basis ι ℝ S) (w : ι → ℝ) : End ℂ Distr :=
  distributionTestAction ((-1 / 4 : ℝ) • summandQuadraticMultiplierOnTests proj b w)

/-- The transpose of the quadratic derivatives along the summand. -/
def summandQuadraticLowering (incl : S →ₗ[ℝ] E) (b : Basis ι ℝ S) (w : ι → ℝ) : End ℂ Distr :=
  distributionTestAction (summandQuadraticDifferentialOnTests incl b w)

private def shiftedSummandEulerOnTests : TestOperators :=
  vectorFieldDivergenceTest (summandEulerField incl proj).contDiff.contDiffOn +
    ((finrank ℝ S : ℝ) / 2) • 1

/-- Euler differentiation along the summand plus half the dimension of the summand. -/
def shiftedSummandEuler : End ℂ Distr :=
  distributionTestAction (shiftedSummandEulerOnTests incl proj)

theorem shiftedSummandEuler_eq :
    shiftedSummandEuler (Ω := Ω) incl proj =
      linearFieldDistributionAction (summandEulerField incl proj) +
        ((finrank ℝ S : ℝ) / 2) • 1 := by
  rw [shiftedSummandEuler, shiftedSummandEulerOnTests, map_add, map_smul,
    distributionTestAction_one]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem tsupport_sum_squares (c : ι → ℝ) (T : ι → TestOperators)
    (hT : ∀ j (f : Tests), tsupport (T j f) ⊆ tsupport f) (f : Tests) :
    tsupport ((∑ j, c j • T j ^ 2) f) ⊆ tsupport f := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra hx'
  apply hx
  simp only [sum_apply, smul_apply, pow_two, mul_apply_eq_comp]
  apply Finset.sum_eq_zero
  intro j _
  have hj : x ∉ tsupport (T j (T j f)) :=
    fun h => hx' ((hT j _).trans (hT j _) h)
  rw [image_eq_zero_of_notMem_tsupport hj, smul_zero]

theorem isVanishingOn_summandQuadraticRaising {D : Distr} {s : Set E}
    (hD : Distribution.IsVanishingOn D s) :
    Distribution.IsVanishingOn (summandQuadraticRaising proj b w D) s := by
  apply isVanishingOn_distributionTestAction _ _ hD
  intro f
  refine (tsupport_smul_subset_right (fun _ : E => (-1 / 4 : ℝ))
    (summandQuadraticMultiplierOnTests proj b w f : E → ℝ)).trans ?_
  exact tsupport_sum_squares w (fun j => M[summandCoordinate proj b j])
    (fun j => tsupport_linearMultiplierOnTests_subset (summandCoordinate proj b j)) f

omit [FiniteDimensional ℝ E] in
theorem isVanishingOn_summandQuadraticLowering {D : Distr} {s : Set E}
    (hD : Distribution.IsVanishingOn D s) :
    Distribution.IsVanishingOn (summandQuadraticLowering incl b w D) s :=
  isVanishingOn_distributionTestAction _ (tsupport_sum_squares (fun j => (w j)⁻¹)
    (fun j => D[incl (b j)]) (fun j => tsupport_directionalDerivativeOnTests_subset (incl (b j)))) hD

variable (hsplit : proj.comp incl = 1)

include hsplit in
private theorem summandEulerField_apply_incl (x : S) :
    summandEulerField incl proj (incl x) = incl x := by
  change incl (proj (incl x)) = incl x
  exact congrArg incl (LinearMap.congr_fun hsplit x)

omit [Fintype ι] in
include hsplit in
private theorem summandCoordinate_comp_euler (j : ι) :
    (summandCoordinate proj b j).comp (summandEulerField incl proj) =
      summandCoordinate proj b j := by
  ext x
  change b.coord j (proj (incl (proj x))) = b.coord j (proj x)
  exact congrArg (b.coord j) (LinearMap.congr_fun hsplit (proj x))

variable [FiniteDimensional ℝ S]

include hsplit in
private theorem trace_summandEulerField :
    LinearMap.trace ℝ E (summandEulerField incl proj).toLinearMap = finrank ℝ S := by
  change LinearMap.trace ℝ E (incl.comp proj) = _
  rw [LinearMap.trace_comp_comm', hsplit]
  exact LinearMap.trace_id ℝ S

include hsplit in
private theorem divergenceTest_summandEulerField :
    vectorFieldDivergenceTest (Ω := Ω) (summandEulerField incl proj).contDiff.contDiffOn =
      -(∑ j, M[summandCoordinate proj b j] * D[incl (b j)]) -
        (finrank ℝ S : ℝ) • 1 := by
  apply ContinuousLinearMap.ext
  intro f
  ext x
  simp only [sub_apply, neg_apply, sum_apply, smul_apply]
  change vectorFieldDivergenceTest (summandEulerField incl proj).contDiff.contDiffOn f x =
    -(∑ j, linearMultiplierOnTests (summandCoordinate proj b j)
      (directionalDerivativeOnTests (incl (b j)) f) x) - (finrank ℝ S : ℝ) * f x
  rw [vectorFieldDivergenceTest_apply, vectorFieldDivergence_linear,
    trace_summandEulerField incl proj hsplit]
  simp only [directionalDerivativeOnTests_apply, linearMultiplierOnTests_apply]
  have hsum : (∑ j, fderiv ℝ f x (incl (b j)) * summandCoordinate proj b j x) =
      fderiv ℝ f x (summandEulerField incl proj x) := by
    change (∑ j, fderiv ℝ f x (incl (b j)) * b.coord j (proj x)) = _
    calc
      _ = ∑ j, fderiv ℝ f x (incl (b.coord j (proj x) • b j)) := by
        simp only [map_smul, smul_eq_mul, mul_comm]
      _ = _ := by
        rw [← map_sum, ← map_sum]
        exact congrArg (fun y => fderiv ℝ f x (incl y)) (b.sum_repr (proj x))
  rw [hsum]
  ring

private theorem lie_mul_right {R : Type*} [Ring R] (a b c : R) :
    ⁅a, b * c⁆ = ⁅a, b⁆ * c + b * ⁅a, c⁆ := by
  simp only [Ring.lie_def]
  noncomm_ring

private theorem lie_square_square_of_lie_eq_one {R : Type*} [Ring R] {a b : R}
    (h : ⁅a, b⁆ = 1) : ⁅a ^ 2, b ^ 2⁆ = 4 • (b * a) + 2 • 1 := by
  have hleft (c : R) : ⁅a * a, c⁆ = a * ⁅a, c⁆ + ⁅a, c⁆ * a := by
    simp only [Ring.lie_def]
    noncomm_ring
  have hab : a * b = b * a + 1 := sub_eq_iff_eq_add'.mp h
  simp only [pow_two, hleft, lie_mul_right, h, one_mul, mul_one, add_mul, mul_add, hab]
  abel

include hsplit in
private theorem summandQuadraticTest_lie (hw : ∀ j, w j ≠ 0) :
    ⁅summandQuadraticDifferentialOnTests (Ω := Ω) incl b w,
        (-1 / 4 : ℝ) • summandQuadraticMultiplierOnTests (Ω := Ω) proj b w⁆ =
      shiftedSummandEulerOnTests incl proj := by
  classical
  let d (j : ι) := D[incl (b j)]
  let m (j : ι) := M[summandCoordinate proj b j]
  have hcoord (i j : ι) : ⁅d i, m j⁆ = (if i = j then 1 else 0 : ℝ) • 1 := by
    rw [Ring.lie_def, directionalDerivativeOnTests_mul_linearMultiplierOnTests,
      add_sub_cancel_left]
    change b.coord j (proj (incl (b i))) • 1 = _
    rw [show proj (incl (b i)) = b i from LinearMap.congr_fun hsplit (b i)]
    simp [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  have hsum (i : ι) :
      (∑ j, w j • ((w i)⁻¹ • ⁅d i ^ 2, m j ^ 2⁆)) = 4 • (m i * d i) + 2 • 1 := by
    rw [Finset.sum_eq_single i]
    · rw [smul_smul, mul_inv_cancel₀ (hw i), one_smul]
      exact lie_square_square_of_lie_eq_one (by simp [hcoord])
    · intro j _ hji
      have h : Commute (d i) (m j) := by
        apply sub_eq_zero.mp
        simpa [Ring.lie_def, Ne.symm hji] using hcoord i j
      simp [Ring.lie_def, (h.pow_pow 2 2).eq]
    · simp
  rw [lie_smul, summandQuadraticDifferentialOnTests, summandQuadraticMultiplierOnTests, sum_lie_sum]
  simp only [smul_lie, lie_smul]
  change (-1 / 4 : ℝ) • (∑ i, ∑ j, w j • ((w i)⁻¹ • ⁅d i ^ 2, m j ^ 2⁆)) = _
  simp_rw [hsum]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, shiftedSummandEulerOnTests,
    divergenceTest_summandEulerField incl proj b hsplit, Finset.sum_const,
    Finset.card_univ, ← Module.finrank_eq_card_basis b]
  simp only [← Nat.cast_smul_eq_nsmul ℝ]
  module

omit [FiniteDimensional ℝ E] in
private theorem lie_shiftedEuler_sum_squares (T : TestOperators) (a c : ℝ)
    (X : ι → TestOperators) (u : ι → ℝ) (hX : ∀ j, ⁅T, X j⁆ = c • X j) :
    ⁅T + a • 1, ∑ j, u j • X j ^ 2⁆ = (2 * c) • ∑ j, u j • X j ^ 2 := by
  rw [add_lie]
  have hzero : ⁅a • (1 : TestOperators), ∑ j, u j • X j ^ 2⁆ = 0 := by
    rw [smul_lie, Ring.lie_def, one_mul, mul_one, sub_self, smul_zero]
  rw [hzero, add_zero, lie_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lie_smul, pow_two, lie_mul_right, hX, smul_mul_assoc, mul_smul_comm]
  module

omit [FiniteDimensional ℝ S] in
include hsplit in
private theorem shiftedSummandEulerOnTests_lie_multiplier :
    ⁅shiftedSummandEulerOnTests (Ω := Ω) incl proj,
        summandQuadraticMultiplierOnTests (Ω := Ω) proj b w⁆ =
      (-2 : ℝ) • summandQuadraticMultiplierOnTests proj b w := by
  let A := summandEulerField incl proj
  let T := vectorFieldDivergenceTest (Ω := Ω) A.contDiff.contDiffOn
  have hX (j : ι) : ⁅T, M[summandCoordinate proj b j]⁆ =
      (-1 : ℝ) • M[summandCoordinate proj b j] := by
    dsimp only [T]
    rw [Ring.lie_def, vectorFieldDivergenceTest_linear_mul_linearMultiplierOnTests,
      summandCoordinate_comp_euler incl proj b hsplit, neg_one_smul]
    abel
  simpa only [shiftedSummandEulerOnTests, summandQuadraticMultiplierOnTests, mul_neg, mul_one] using
    lie_shiftedEuler_sum_squares T ((finrank ℝ S : ℝ) / 2) (-1) _ w hX

omit [FiniteDimensional ℝ S] in
include hsplit in
private theorem shiftedSummandEulerOnTests_lie_differential :
    ⁅shiftedSummandEulerOnTests (Ω := Ω) incl proj,
        summandQuadraticDifferentialOnTests (Ω := Ω) incl b w⁆ =
      (2 : ℝ) • summandQuadraticDifferentialOnTests incl b w := by
  let A := summandEulerField incl proj
  let T := vectorFieldDivergenceTest (Ω := Ω) A.contDiff.contDiffOn
  have hX (j : ι) : ⁅T, D[incl (b j)]⁆ = (1 : ℝ) • D[incl (b j)] := by
    dsimp only [T]
    rw [Ring.lie_def, vectorFieldDivergenceTest_linear_mul_directionalDerivativeOnTests,
      summandEulerField_apply_incl incl proj hsplit, add_sub_cancel_left, one_smul]
  simpa only [shiftedSummandEulerOnTests, summandQuadraticDifferentialOnTests, mul_one] using
    lie_shiftedEuler_sum_squares T ((finrank ℝ S : ℝ) / 2) 1 _ (fun j => (w j)⁻¹) hX

include hsplit in
/-- The raising and lowering commutator is shifted summand dilation. -/
theorem summandQuadraticRaising_lie_lowering (hw : ∀ j, w j ≠ 0) :
    ⁅summandQuadraticRaising (Ω := Ω) proj b w, summandQuadraticLowering (Ω := Ω) incl b w⁆ =
      shiftedSummandEuler incl proj := by
  rw [summandQuadraticRaising, summandQuadraticLowering, ← distributionTestAction_lie,
    summandQuadraticTest_lie incl proj b w hsplit hw]
  rfl

omit [FiniteDimensional ℝ S] in
include hsplit in
/-- The raising action has Euler weight two. -/
theorem shiftedSummandEuler_lie_raising :
    ⁅shiftedSummandEuler (Ω := Ω) incl proj, summandQuadraticRaising (Ω := Ω) proj b w⁆ =
      2 • summandQuadraticRaising proj b w := by
  rw [shiftedSummandEuler, summandQuadraticRaising, ← distributionTestAction_lie,
    ← lie_skew, lie_smul, shiftedSummandEulerOnTests_lie_multiplier incl proj b w hsplit]
  simp only [map_neg, map_smul, ← Nat.cast_smul_eq_nsmul ℝ]
  module

omit [FiniteDimensional ℝ S] in
include hsplit in
/-- The lowering action has Euler weight negative two. -/
theorem shiftedSummandEuler_lie_lowering :
    ⁅shiftedSummandEuler (Ω := Ω) incl proj, summandQuadraticLowering (Ω := Ω) incl b w⁆ =
      -(2 • summandQuadraticLowering incl b w) := by
  rw [shiftedSummandEuler, summandQuadraticLowering, ← distributionTestAction_lie,
    ← lie_skew, shiftedSummandEulerOnTests_lie_differential incl proj b w hsplit]
  simp only [map_neg, map_smul, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat]

end Langlands.HarmonicAnalysis
