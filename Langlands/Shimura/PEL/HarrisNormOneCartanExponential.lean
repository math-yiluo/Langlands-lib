import Langlands.Analysis.OneParameterExponential
import Langlands.Geometry.Manifold.BoundarylessConjugationSlice
import Langlands.Shimura.PEL.HarrisNormOneTemperedTangent

/-! # The matrix exponential of a commuting tangent slice -/

noncomputable section

open Algebra Function NormedSpace NumberField
open Langlands.Analysis.OneParameter Langlands.Geometry.Manifold
open scoped BigOperators Classical ContDiff Manifold Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → F →+* ℂ} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "G₁" => ↥(normOne D.rationalInvolution)
local notation "M" => ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)
local notation "𝔧" => normOneMatrixLie D C
local notation "I₁" => 𝓘(ℝ, ↥𝔧)
local notation "ρ" => normOneMatrixRealization D C

private local instance : TopologicalSpace M :=
  (inferInstance : PseudoMetricSpace M).toUniformSpace.toTopologicalSpace
private local instance : T2Space G₁ := by
  let : Module.Finite ℚ A := D.finite_rat
  exact t2Space_normOne D.rationalInvolution
private local instance : ChartedSpace ↥𝔧 G₁ := normOneChartedSpace D C
private local instance : LieGroup I₁ ∞ G₁ := normOneLieGroup D C
private local instance : CompleteSpace ↥𝔧 := FiniteDimensional.complete ℝ _

private theorem realization_oneParameter (X : 𝔧) (t : ℝ) :
    ρ (boundarylessOneParameterSubgroup (I := I₁) (G := G₁) X (Multiplicative.ofAdd t)) =
      exp (t • (X : M)) := by
  let γ := boundarylessOneParameterSubgroup (I := I₁) (G := G₁) X
  let c (s : ℝ) := γ (Multiplicative.ofAdd s)
  let f (s : ℝ) := ρ (c s)
  have hγ := isMIntegralCurve_boundarylessOneParameterSubgroup (I := I₁) (G := G₁) X
  have hfcont : Continuous f :=
    (contMDiff_normOneMatrixRealization D C).continuous.comp hγ.continuous
  have hf0 : f 0 = 1 := (congrArg ρ γ.map_one).trans (map_one ρ)
  have hfadd (s t : ℝ) : f (s + t) = f s * f t :=
    (congrArg ρ (γ.map_mul (Multiplicative.ofAdd s) (Multiplicative.ofAdd t))).trans
      (map_mul ρ _ _)
  obtain ⟨Y, hY, _⟩ := exists_exp_of_continuous_add_mul f hfcont hf0 hfadd
  have hρ := (contMDiff_normOneMatrixRealization D C).mdifferentiable (by simp) (1 : G₁)
  have hdρ : HasMFDerivAt I₁ 𝓘(ℝ, M) ρ (c 0) (𝔧).subtypeL := by
    change HasMFDerivAt I₁ 𝓘(ℝ, M) ρ (γ 1) (𝔧).subtypeL
    rw [γ.map_one]
    have h := hρ.hasMFDerivAt
    rw [show mfderiv I₁ 𝓘(ℝ, M) ρ (1 : G₁) = (𝔧).subtypeL from
      tangent_normOneMatrixRealization D C] at h
    exact h
  have hdγ := hγ 0
  have hdf : HasDerivAt f (X : M) 0 := by
    have h := (hdρ.comp (f := c) (0 : ℝ) hdγ).hasFDerivAt.hasDerivAt
    change HasDerivAt f
      ((𝔧).subtypeL (((1 : ℝ →L[ℝ] ℝ).smulRight
        (mulInvariantVectorField (I := I₁) X (γ 1))) 1)) 0 at h
    have hγ1 : γ 1 = (1 : G₁) := map_one γ
    have hvel : mulInvariantVectorField (I := I₁) X (γ 1) = X := by
      rw [hγ1, mulInvariantVectorField_one]
    rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul, hvel] at h
    exact h
  have hdY : HasDerivAt f Y 0 := by
    rw [funext hY]
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) Y 0
  exact (hY t).trans (congrArg (fun Z : M => exp (t • Z)) (hdY.unique hdf))

/-- In the matrix realization, the ordered parameter product of a commuting
tangent subspace equals the exponential of its parameter. -/
def HarrisNormOneCommutingSliceExponentialStatement : Prop :=
  ∀ (P : Submodule ℝ 𝔧), (∀ X Y : P, Commute ((X.val : 𝔧) : M) ((Y.val : 𝔧) : M)) →
    ∀ x : P, ρ (subspaceParameterProduct I₁ P x) = exp ((x.val : 𝔧) : M)

theorem harrisNormOneCommutingSliceExponential :
    HarrisNormOneCommutingSliceExponentialStatement D C := by
  intro P hP x
  let : Module.Free ℝ ↥P := Module.Free.of_divisionRing ℝ ↥P
  let b := Module.finBasis ℝ ↥P
  let v (i : Fin (Module.finrank ℝ P)) : P := b.repr x i • b i
  let l := List.finRange (Module.finrank ℝ P)
  have hsum : (l.map v).sum = x := by
    rw [← List.sum_toFinset v (List.nodup_finRange _), List.toFinset_finRange]
    exact b.sum_repr x
  have hexp (L : List (Fin (Module.finrank ℝ P))) :
      ((L.map fun i => exp (((v i).val : 𝔧) : M)).prod) =
        exp ((((L.map v).sum).val : 𝔧) : M) := by
    induction L with
    | nil => simp
    | cons i L ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, Submodule.coe_add]
      rw [ih, exp_add_of_commute (hP (v i) (L.map v).sum)]
  change ρ ((l.map fun i => boundarylessOneParameterSubgroup (I := I₁) (G := G₁)
    (b i : 𝔧) (Multiplicative.ofAdd (b.equivFun x i))).prod) = _
  rw [map_list_prod, List.map_map]
  simp_rw [Function.comp_def, realization_oneParameter D C]
  exact (hexp l).trans (congrArg (fun y : P => exp ((y.val : 𝔧) : M)) hsum)

/-- The parameter product is additive on a commuting tangent subspace. -/
theorem harrisNormOneCommutingSlice_add (P : Submodule ℝ 𝔧)
    (hP : ∀ X Y : P, Commute ((X.val : 𝔧) : M) ((Y.val : 𝔧) : M)) (x y : P) :
    subspaceParameterProduct I₁ (G := G₁) P (x + y) =
      subspaceParameterProduct I₁ P x * subspaceParameterProduct I₁ P y := by
  apply (isClosedEmbedding_normOneMatrixUnit D C).injective
  apply Units.ext
  change ρ (subspaceParameterProduct I₁ P (x + y)) =
    ρ (subspaceParameterProduct I₁ P x * subspaceParameterProduct I₁ P y)
  rw [map_mul, harrisNormOneCommutingSliceExponential D C P hP,
    harrisNormOneCommutingSliceExponential D C P hP,
    harrisNormOneCommutingSliceExponential D C P hP, Submodule.coe_add, Submodule.coe_add,
    exp_add_of_commute (hP x y)]

end Langlands.Shimura.KottwitzReal
