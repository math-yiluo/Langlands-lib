import Langlands.Representation.Archimedean.CoverMinimalSchwartzSplitAverage

/-! # Geometric growth of split translations and their normalization -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- Evaluating a complex split parameter at a fixed real split vector. -/
def complexDualEvalCLM (X : P.splitPart) : P.ComplexDual →L[ℂ] ℂ := by
  let : FiniteDimensional ℂ P.ComplexDual := (ComplexDual.coordinates P).symm.finiteDimensional
  let e : P.ComplexDual →ₗ[ℂ] ℂ :=
    { toFun := fun ν => ν X
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.toContinuousLinearMap

@[simp] theorem complexDualEvalCLM_apply (X : P.splitPart) (ν : P.ComplexDual) :
    P.complexDualEvalCLM X ν = ν X := rfl

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p)

local notation "K" => R.coverMaximalCompact p
local notation "A" => coverAlgebraicScale R p
local notation "a" => fun s : ℝ => P.coverA p (s • P.regularElement)

include hp in
private theorem coverA_regular_natCast (n : ℕ) : a (n : ℝ) = a 1 ^ n := by
  induction n with
  | zero => simp [P.coverA_zero p hp]
  | succ n ih =>
      change P.coverA p ((n : ℝ) • P.regularElement) =
        P.coverA p ((1 : ℝ) • P.regularElement) ^ n at ih
      change P.coverA p (((n + 1 : ℕ) : ℝ) • P.regularElement) = _
      rw [Nat.cast_succ, add_smul, P.coverA_add p hp, ih, pow_succ]

variable [CompactSpace (R.coverMaximalCompact p)]

include hp in
/-- The scale of the compact family of integer split translates grows
at most geometrically in the translation parameter. -/
theorem exists_coverSplitAverageTranslate_scale_nat_le :
    ∃ B ≥ (1 : ℝ), ∀ (n : ℕ) (k : K),
      A (P.coverSplitAverageTranslate p (n : ℝ) k) ≤ B * A (a 1) ^ n := by
  have h : Continuous (fun k : K => A (k : E)) :=
    (R.continuous_coverAlgebraicScale p hp).comp continuous_subtype_val
  obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image h.continuousOn
  let D := max 1 C
  have hD (k : K) : A (k : E) ≤ D := (hC ⟨k, mem_univ _, rfl⟩).trans (le_max_right _ _)
  have hD₁ : 1 ≤ D := le_max_left _ _
  refine ⟨D * A 1, one_le_mul_of_one_le_of_one_le hD₁ (one_le_coverAlgebraicScale R p 1),
    fun n k => ?_⟩
  change A ((k : E) * a (n : ℝ)) ≤ _
  rw [P.coverA_regular_natCast p hp n]
  calc
    _ ≤ A (k : E) * A (a 1 ^ n) := coverAlgebraicScale_mul_le R p _ _
    _ ≤ D * (A 1 * A (a 1) ^ n) :=
      mul_le_mul (hD k) (coverAlgebraicScale_pow_le R p _ _)
        (zero_le_one.trans (one_le_coverAlgebraicScale R p _)) (zero_le_one.trans hD₁)
    _ = _ := (mul_assoc _ _ _).symm

omit [CompactSpace (R.coverMaximalCompact p)] in
private theorem coverRegularSplit_natCast (n : ℕ) :
    P.coverRegularSplit p hp (n : ℝ) = P.coverRegularSplit p hp 1 ^ n := by
  apply Subtype.ext
  simpa only [coverRegularSplit, Subgroup.coe_pow] using P.coverA_regular_natCast p hp n

variable [LocallyCompactSpace (P.coverContractingParabolic p)] [LocallyCompactSpace E]

omit [CompactSpace (R.coverMaximalCompact p)] in
/-- The matrix coefficient scale on integer split translates is a power. -/
theorem coverSplitMatrixCoefficientScale_natCast (ν : P.ComplexDual) (n : ℕ) :
    P.coverSplitMatrixCoefficientScale p hp ν (n : ℝ) =
      P.coverSplitMatrixCoefficientScale p hp ν 1 ^ n := by
  have hD (s : ℝ) : (P.coverOppositeDilationMeasureFactor p hp s).toReal =
      ↑(modularCharacter (P.coverRegularSplit p hp s : E)⁻¹) /
        ↑(modularCharacter (P.coverRegularSplit p hp s)⁻¹) := by
    simp only [coverOppositeDilationMeasureFactor, ENNReal.toReal_div, ENNReal.coe_toReal]
  simp only [coverSplitMatrixCoefficientScale, hD, coverRegularSplit_natCast, Subgroup.coe_pow,
    ← inv_pow, map_pow, NNReal.coe_pow, ← div_pow, Complex.ofReal_pow, mul_pow,
    Nat.cast_smul_eq_nsmul, one_smul, map_nsmul, Complex.exp_nsmul]

omit [CompactSpace (R.coverMaximalCompact p)] in
/-- At a fixed split element, the matrix coefficient scale is entire in
the induction parameter. -/
theorem differentiable_coverSplitMatrixCoefficientScale (s : ℝ) :
    Differentiable ℂ (fun ν : P.ComplexDual => P.coverSplitMatrixCoefficientScale p hp ν s) := by
  let ev := P.complexDualEvalCLM (s • P.regularElement)
  change Differentiable ℂ (fun ν : P.ComplexDual =>
    Complex.exp (ev ν + ev (ComplexDual.ofReal (P := P) P.rho)) *
      ((P.coverOppositeDilationMeasureFactor p hp s).toReal : ℂ)⁻¹)
  exact (Complex.differentiable_exp.comp (ev.differentiable.add_const _)).mul_const _

variable (hP : IsMinimalParabolicPair P)
  [MeasurableSpace E]
  [MeasurableSpace (P.CoverCompactQuotient p)] [MeasurableSpace P.oppositePair.nilradicalLieSpace]
  (κ : Measure (R.coverMaximalCompact p))
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

omit [CompactSpace (R.coverMaximalCompact p)] in
/-- With the compact Schur scalar bounded away from zero, the inverse
normalization grows at most geometrically, uniformly over the compact
parameter set. -/
theorem exists_norm_coverSplitAverageNormalization_nat_le {Q : Set P.ComplexDual}
    (hQ : IsCompact Q) (seed : C(K, V)) (N : ℕ) {β : ℝ} (hβ : 0 < β)
    (hScalar : ∀ ν ∈ Q, β ≤ ‖P.coverOppositeKernelScalar p hp hP κ ν seed N‖) :
    ∃ B ≥ (1 : ℝ), ∀ ν ∈ Q, ∀ n : ℕ,
      ‖P.coverSplitAverageNormalization p hp hP κ ν seed N (n : ℝ)‖ ≤
        β⁻¹ * ‖((P.coverOppositePowerMass p hp hP κ N : ℝ) : ℂ)‖⁻¹ * B ^ n := by
  have hc : Continuous (fun ν : P.ComplexDual => (P.coverSplitMatrixCoefficientScale p hp ν 1)⁻¹) :=
    (P.differentiable_coverSplitMatrixCoefficientScale p hp 1).continuous.inv₀
      (fun ν => P.coverSplitMatrixCoefficientScale_ne_zero p hp ν 1)
  obtain ⟨B, hB⟩ := hQ.bddAbove_image hc.norm.continuousOn
  refine ⟨max 1 B, le_max_left _ _, fun ν hν n => ?_⟩
  have hBν : ‖(P.coverSplitMatrixCoefficientScale p hp ν 1)⁻¹‖ ≤ max 1 B :=
    (hB ⟨ν, hν, rfl⟩).trans (le_max_right _ _)
  simp only [norm_inv] at hBν
  simp only [coverSplitAverageNormalization, norm_mul, P.coverSplitMatrixCoefficientScale_natCast,
    ← inv_pow, norm_pow, norm_inv, mul_assoc]
  exact mul_le_mul ((inv_le_inv₀ (hβ.trans_le (hScalar ν hν)) hβ).mpr (hScalar ν hν))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hBν n) (by positivity))
    (by positivity) (by positivity)

end Langlands.RealReductive.ParabolicPair
