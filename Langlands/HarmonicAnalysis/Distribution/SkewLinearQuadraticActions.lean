import Langlands.HarmonicAnalysis.Distribution.QuadraticDistributionActions
import Mathlib.LinearAlgebra.BilinearForm.Basic

/-!
# Locality and invariance of quadratic distribution actions

The raising, lowering, and shifted Euler actions preserve vanishing on open
sets. The quadratic actions commute with linear fields skew for the form.
-/

noncomputable section

open Function Module TopologicalSpace
open scoped ContDiff Distributions

namespace Langlands.HarmonicAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Opens E} {ι : Type*} [Fintype ι]

local notation "Tests" => 𝓓(Ω, ℝ)
local notation "TestOperators" => (Tests →L[ℝ] Tests)
local notation "Distr" => 𝓓'(Ω, ℂ)
local notation "D[" v "]" => directionalDerivativeOnTests (Ω := Ω) v
local notation "M[" l "]" => linearMultiplierOnTests (Ω := Ω) l

attribute [local instance] LieRing.ofAssociativeRing

/-- Distributions that vanish against all tests supported in a set. -/
def distributionVanishingSubmodule (s : Set E) : Submodule ℂ Distr where
  carrier := {D | Distribution.IsVanishingOn D s}
  zero_mem' := fun _ _ => rfl
  add_mem' {D T} hD hT := by
    intro f hf
    change D f + T f = 0
    rw [hD f hf, hT f hf, add_zero]
  smul_mem' c D hD := by
    intro f hf
    change c • D f = 0
    rw [hD f hf, smul_zero]

theorem isVanishingOn_quadraticRaisingDistributionAction (b : Basis ι ℝ E) (w : ι → ℝ)
    {D : Distr} {s : Set E} (hD : Distribution.IsVanishingOn D s) :
    Distribution.IsVanishingOn (quadraticRaisingDistributionAction b w D) s := by
  apply isVanishingOn_distributionTestAction _ _ hD
  intro f
  refine (tsupport_smul_subset_right (fun _ : E => (-1 / 4 : ℝ))
    (quadraticMultiplierOnTests b w f : E → ℝ)).trans ?_
  exact tsupport_quadraticMultiplierOnTests_subset b w f

omit [FiniteDimensional ℝ E] in
theorem isVanishingOn_quadraticLoweringDistributionAction (b : Basis ι ℝ E) (w : ι → ℝ)
    {D : Distr} {s : Set E} (hD : Distribution.IsVanishingOn D s) :
    Distribution.IsVanishingOn (quadraticLoweringDistributionAction b w D) s :=
  isVanishingOn_distributionTestAction _ (tsupport_quadraticDifferentialOnTests_subset b w) hD

theorem isVanishingOn_shiftedEulerDistributionAction {D : Distr} {s : Set E}
    (hD : Distribution.IsVanishingOn D s) :
    Distribution.IsVanishingOn (shiftedEulerDistributionAction D) s := by
  rw [shiftedEulerDistributionAction_eq]
  intro f hf
  have he : eulerDistributionAction D f = 0 :=
    isVanishingOn_linearFieldDistributionAction (ContinuousLinearMap.id ℝ E) D hD f hf
  change eulerDistributionAction D f + ((finrank ℝ E : ℝ) / 2) • D f = 0
  rw [he, hD f hf, smul_zero, add_zero]

omit [FiniteDimensional ℝ E] in
private theorem commutator_sum_weighted_squares (T : TestOperators) (X : ι → TestOperators)
    (w : ι → ℝ) (a : ι → ι → ℝ)
    (hT : ∀ i, ⁅T, X i⁆ = ∑ j, a i j • X j)
    (ha : ∀ i j, w i * a i j = -(w j * a j i)) :
    ⁅T, ∑ i, w i • X i ^ 2⁆ = 0 := by
  have hmul (x y : TestOperators) : ⁅T, x * y⁆ = ⁅T, x⁆ * y + x * ⁅T, y⁆ := by
    simp only [Ring.lie_def]
    noncomm_ring
  simp_rw [lie_sum, lie_smul, pow_two, hmul, hT, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, ← Finset.sum_add_distrib, ← smul_add, Finset.smul_sum, smul_smul]
  let S := ∑ i, ∑ j, (w i * a i j) • (X j * X i + X i * X j)
  change S = 0
  have hS : S = -S := by
    dsimp only [S]
    simp only [← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [ha i j, neg_smul, add_comm]
  have hSzero : (2 : ℝ) • S = 0 := by rw [two_smul, ← neg_eq_iff_add_eq_zero]; exact hS.symm
  exact (smul_eq_zero.mp hSzero).resolve_left (by norm_num)

omit [FiniteDimensional ℝ E] [Fintype ι] in
private theorem weighted_coord_skew (b : Basis ι ℝ E) (B : LinearMap.BilinForm ℝ E)
    (hB : B.IsSymm) (hb : ∀ i j, i ≠ j → B (b i) (b j) = 0)
    (A : E →L[ℝ] E) (hA : ∀ x y, B (A x) y = -B x (A y)) :
    ∀ i j, B (b i) (b i) * b.coord i (A (b j)) =
      -(B (b j) (b j) * b.coord j (A (b i))) := by
  classical
  have h (i : ι) : B (b i) = B (b i) (b i) • b.coord i := by
    apply b.ext
    intro j
    by_cases hij : i = j
    · subst j
      simp
    · simp [hb i j hij, Basis.coord_apply, Basis.repr_self, Ne.symm hij]
  intro i j
  have hh := hA (b j) (b i)
  rw [hB.eq (A (b j)) (b i), h i, h j] at hh
  exact hh

private theorem linearForm_comp_eq_sum_coord (b : Basis ι ℝ E) (ℓ : E →L[ℝ] ℝ)
    (A : E →L[ℝ] E) :
    ℓ.comp A = ∑ j, ℓ (A (b j)) • (b.coord j).toContinuousLinearMap := by
  apply ContinuousLinearMap.coe_injective
  apply b.ext
  intro i
  classical
  simp [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]

private theorem linearFieldTest_lie_quadraticMultiplier (b : Basis ι ℝ E)
    (B : LinearMap.BilinForm ℝ E) (hB : B.IsSymm)
    (hb : ∀ i j, i ≠ j → B (b i) (b j) = 0)
    (A : E →L[ℝ] E) (hA : ∀ x y, B (A x) y = -B x (A y)) :
    ⁅vectorFieldDivergenceTest (Ω := Ω) A.contDiff.contDiffOn,
      quadraticMultiplierOnTests (Ω := Ω) b (fun i => B (b i) (b i))⁆ = 0 := by
  let T := vectorFieldDivergenceTest (Ω := Ω) A.contDiff.contDiffOn
  let X (i : ι) := M[(b.coord i).toContinuousLinearMap]
  let w (i : ι) := B (b i) (b i)
  let a (i j : ι) := -b.coord i (A (b j))
  change ⁅T, ∑ i, w i • X i ^ 2⁆ = 0
  apply commutator_sum_weighted_squares T X w a
  · intro i
    dsimp only [T, X]
    rw [Ring.lie_def, vectorFieldDivergenceTest_linear_mul_linearMultiplierOnTests]
    rw [sub_sub_cancel_left, linearForm_comp_eq_sum_coord b,
      map_sum, ← Finset.sum_neg_distrib]
    simp only [map_smul, a, neg_smul, LinearMap.coe_toContinuousLinearMap']
  · intro i j
    dsimp only [a, w]
    rw [mul_neg, mul_neg, neg_neg, weighted_coord_skew b B hB hb A hA, neg_neg]

private theorem linearFieldTest_lie_quadraticDifferential (b : Basis ι ℝ E)
    (B : LinearMap.BilinForm ℝ E) (hB : B.IsSymm)
    (hb : ∀ i j, i ≠ j → B (b i) (b j) = 0) (hn : ∀ i, B (b i) (b i) ≠ 0)
    (A : E →L[ℝ] E) (hA : ∀ x y, B (A x) y = -B x (A y)) :
    ⁅vectorFieldDivergenceTest (Ω := Ω) A.contDiff.contDiffOn,
      quadraticDifferentialOnTests (Ω := Ω) b (fun i => B (b i) (b i))⁆ = 0 := by
  let T := vectorFieldDivergenceTest (Ω := Ω) A.contDiff.contDiffOn
  let X (i : ι) := D[b i]
  let w (i : ι) := B (b i) (b i)
  let a (i j : ι) := b.coord j (A (b i))
  change ⁅T, ∑ i, (w i)⁻¹ • X i ^ 2⁆ = 0
  apply commutator_sum_weighted_squares T X (fun i => (w i)⁻¹) a
  · intro i
    dsimp only [T, X]
    rw [Ring.lie_def, vectorFieldDivergenceTest_linear_mul_directionalDerivativeOnTests,
      add_sub_cancel_left]
    simpa only [map_sum, map_smul, a, Basis.coord_apply] using
      congrArg (directionalDerivativeOnTests (Ω := Ω))
      (b.sum_repr (A (b i))).symm
  · intro i j
    have h := weighted_coord_skew b B hB hb A hA j i
    change (w i)⁻¹ * b.coord j (A (b i)) = -((w j)⁻¹ * b.coord i (A (b j)))
    field_simp [show w i ≠ 0 from hn i, show w j ≠ 0 from hn j]
    simpa only [mul_comm, neg_mul] using h

/-- Quadratic multiplication commutes with the distributional derivative
of a linear field skew for the bilinear form. -/
theorem commute_quadraticRaising_linearField (b : Basis ι ℝ E)
    (B : LinearMap.BilinForm ℝ E) (hB : B.IsSymm)
    (hb : ∀ i j, i ≠ j → B (b i) (b j) = 0)
    (A : E →L[ℝ] E) (hA : ∀ x y, B (A x) y = -B x (A y)) :
    Commute (quadraticRaisingDistributionAction (Ω := Ω) b (fun i => B (b i) (b i)))
      (linearFieldDistributionAction A) := by
  have h := linearFieldTest_lie_quadraticMultiplier (Ω := Ω) b B hB hb A hA
  have hh : ⁅vectorFieldDivergenceTest (Ω := Ω) A.contDiff.contDiffOn,
      (-1 / 4 : ℝ) • quadraticMultiplierOnTests (Ω := Ω) b (fun i => B (b i) (b i))⁆ = 0 := by
    rw [lie_smul, h, smul_zero]
  have hT := congrArg distributionTestAction hh
  rw [distributionTestAction_lie, map_zero] at hT
  exact sub_eq_zero.mp hT

/-- The inverse-form differential action commutes with the distributional
derivative of a linear field skew for the bilinear form. -/
theorem commute_quadraticLowering_linearField (b : Basis ι ℝ E)
    (B : LinearMap.BilinForm ℝ E) (hB : B.IsSymm)
    (hb : ∀ i j, i ≠ j → B (b i) (b j) = 0) (hn : ∀ i, B (b i) (b i) ≠ 0)
    (A : E →L[ℝ] E) (hA : ∀ x y, B (A x) y = -B x (A y)) :
    Commute (quadraticLoweringDistributionAction (Ω := Ω) b (fun i => B (b i) (b i)))
      (linearFieldDistributionAction A) := by
  have h := linearFieldTest_lie_quadraticDifferential (Ω := Ω) b B hB hb hn A hA
  have hT := congrArg distributionTestAction h
  rw [distributionTestAction_lie, map_zero] at hT
  exact sub_eq_zero.mp hT

end Langlands.HarmonicAnalysis
