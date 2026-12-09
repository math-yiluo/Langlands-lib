import Langlands.Algebra.BaseChangeEigenvectors
import Langlands.Representation.Archimedean.MatrixRadialSlice
import Langlands.Shimura.PEL.HarrisNormOneCartanExponential
import Langlands.Shimura.PEL.HarrisNormOneTemperedComplexification
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! # The matrix radial identity on a Harris Cartan slice -/

noncomputable section

open Algebra Function NormedSpace NumberField
open Langlands.Analysis Langlands.Archimedean Langlands.Geometry.Manifold
open scoped BigOperators Classical ContDiff Manifold Matrix.Norms.Operator TensorProduct Topology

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
local notation "I" => E →+* ℝ
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "𝔧" => normOneMatrixLie D C
local notation "I₁" => 𝓘(ℝ, ↥𝔧)
local notation "𝔤ℂ" => ComplexGroupLieAlgebra I₁ G₁
local notation "ρ" => normOneMatrixRealization D C
local notation "K(" a ")" => (conjugationDifference I₁ a).ker
local notation "unit" => Kostant.unit ℂ (fun _ : I => n)

private local instance : TopologicalSpace M :=
  (inferInstance : PseudoMetricSpace M).toUniformSpace.toTopologicalSpace
private local instance : T2Space G₁ := by
  let : Module.Finite ℚ A := D.finite_rat
  exact t2Space_normOne D.rationalInvolution
private local instance : ChartedSpace ↥𝔧 G₁ := normOneChartedSpace D C
private local instance : LieGroup I₁ ∞ G₁ := normOneLieGroup D C
private local instance : LieGroup I₁ (minSmoothness ℝ 3) G₁ :=
  LieGroup.of_le (n := ∞) (by simp)
private local instance : CompleteSpace ↥𝔧 := FiniteDimensional.complete ℝ _

attribute [local instance 100] LieRing.ofAssociativeRing

private def matrixConjugation (s : Mˣ) : M ≃ₐ[ℂ] M :=
  MulSemiringAction.toAlgEquiv ℂ M (ConjAct.toConjAct s)

/-- Realize a norm-one point in a chosen complex matrix basis. -/
def normOneConjugatedMatrixRealization (s : Mˣ) : G₁ →* M :=
  (matrixConjugation s).toAlgHom.toMonoidHom.comp ρ

/-- Realize the complexified tangent in the same complex matrix basis. -/
def normOneConjugatedLieEquiv (s : Mˣ) : 𝔤ℂ ≃ₗ⁅ℂ⁆ M :=
  (normOneComplexTangentEquiv D C).trans (matrixConjugation s).toLieEquiv

local notation "R" => normOneConjugatedMatrixRealization D C
local notation "e" => normOneConjugatedLieEquiv D C

theorem normOneConjugatedMatrixRealization_apply (s : Mˣ) (a : G₁) :
    R s a = (s : M) * ρ a * ↑s⁻¹ := rfl

private theorem conjugatedLieEquiv_adjoint (s : Mˣ) (a : G₁) (Y : 𝔤ℂ) :
    e s (complexGroupAdjoint I₁ a Y) = R s a * e s Y * R s a⁻¹ := by
  change matrixConjugation s
      (normOneComplexTangentEquiv D C ((groupTangentConjugation I₁ a).toLinearMap.baseChange ℂ Y)) =
    _
  rw [normOneComplexTangentEquiv_conjugation, map_mul, map_mul]
  rfl

private theorem commute_realization_of_mem_slice (a : G₁) (X : K(a)) :
    Commute (ρ a) ((X.val : 𝔧) : M) := by
  have hfix : groupTangentConjugation I₁ a⁻¹ (X.val : 𝔧) = X.val := by
    let B : ↥𝔧 →ₗ[ℝ] ↥𝔧 := (groupTangentConjugation I₁ a⁻¹).toLinearMap
    let b : ↥𝔧 →ₗ[ℝ] ↥𝔧 := B - LinearMap.id
    have h : b X.val = 0 := LinearMap.mem_ker.mp X.property
    simp only [b, LinearMap.sub_apply, LinearMap.id_apply] at h
    change B X.val = X.val
    exact sub_eq_zero.mp h
  have h := coe_normOneTangent_conjugation D C a⁻¹ (X.val : 𝔧)
  rw [hfix, inv_inv] at h
  change ρ a * (𝔧).subtype X.val = (𝔧).subtype X.val * ρ a
  conv_lhs => rw [h]
  rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

private theorem diagonal_of_commute {c : Fin n → ℂ} (hc : Injective c)
    {X : Matrix (Fin n) (Fin n) ℂ} (h : Commute (Matrix.diagonal c) X) :
    X = Matrix.diagonal (fun i => X i i) := by
  ext i j
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
  rw [Matrix.diagonal_apply_ne _ hij]
  by_contra hx
  have hentry := congrArg (fun Y : Matrix (Fin n) (Fin n) ℂ => Y i j) h.eq
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (X i j)] at hentry
  exact hc.ne hij (mul_right_cancel₀ hx hentry)

private theorem conjugated_slice_diagonal (a : G₁) (s : Mˣ) (c : I → Fin n → ℂ)
    (ha : R s a = fun v => Matrix.diagonal (c v)) (hc : ∀ v, Injective (c v))
    (X : K(a)) (v : I) :
    matrixConjugation s ((X.val : 𝔧) : M) v =
      Matrix.diagonal (fun i => matrixConjugation s ((X.val : 𝔧) : M) v i i) := by
  apply diagonal_of_commute (hc v)
  have h := (commute_realization_of_mem_slice D C a X).map (matrixConjugation s)
  change Commute (R s a) (matrixConjugation s ((X.val : 𝔧) : M)) at h
  rw [ha] at h
  exact h.map (Pi.evalRingHom (fun _ : I => Matrix (Fin n) (Fin n) ℂ) v)

private theorem slice_commute (a : G₁) (s : Mˣ) (c : I → Fin n → ℂ)
    (ha : R s a = fun v => Matrix.diagonal (c v)) (hc : ∀ v, Injective (c v))
    (X Y : K(a)) : Commute ((X.val : 𝔧) : M) ((Y.val : 𝔧) : M) := by
  apply (matrixConjugation s).injective
  rw [map_mul, map_mul]
  funext v
  change matrixConjugation s ((X.val : 𝔧) : M) v *
      matrixConjugation s ((Y.val : 𝔧) : M) v =
    matrixConjugation s ((Y.val : 𝔧) : M) v *
      matrixConjugation s ((X.val : 𝔧) : M) v
  rw [conjugated_slice_diagonal D C a s c ha hc X v,
    conjugated_slice_diagonal D C a s c ha hc Y v, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

omit [NumberField E] [NumberField.IsTotallyReal E] in
private theorem diagonal_mul_unit (c : I → Fin n → ℂ) (v : I) (i j : Fin n) :
    (fun w => Matrix.diagonal (c w)) * unit v i j = c v i • unit v i j := by
  funext w
  by_cases h : w = v
  · subst w
    ext p q
    simp only [Pi.mul_apply, Pi.smul_apply, Kostant.unit, Pi.single_eq_same,
      Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, Matrix.single, Matrix.of_apply]
    split <;> simp_all
  · simp [Kostant.unit, h]

omit [NumberField E] [NumberField.IsTotallyReal E] in
private theorem unit_mul_diagonal (c : I → Fin n → ℂ) (v : I) (i j : Fin n) :
    unit v i j * (fun w => Matrix.diagonal (c w)) = c v j • unit v i j := by
  funext w
  by_cases h : w = v
  · subst w
    ext p q
    simp only [Pi.mul_apply, Pi.smul_apply, Kostant.unit, Pi.single_eq_same,
      Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, Matrix.single, Matrix.of_apply]
    split <;> simp_all
  · simp [Kostant.unit, h]

private theorem sliceTangent_eq_subtype (a : G₁) :
    sliceTangent (E := ↥𝔧) (subspaceParameterProduct I₁ (G := G₁) K(a)) = K(a).subtypeL :=
  (hasMFDerivAt_subspaceParameterProduct I₁ (G := G₁) K(a)).mfderiv

private theorem exists_slice_coordinate_direction (a : G₁) (s : Mˣ) (c : I → Fin n → ℂ)
    (ha : R s a = fun v => Matrix.diagonal (c v)) (v : I) (i : Fin n) :
    ∃ d : ℂ ⊗[ℝ] K(a), e s ((sliceTangent (subspaceParameterProduct I₁ (G := G₁)
      K(a))).toLinearMap.baseChange ℂ d) = unit v i i := by
  let Y := (e s).symm (unit v i i)
  have hY : e s Y = unit v i i := (e s).apply_symm_apply _
  have hcomm : Commute (unit v i i) (R s a) := by
    change unit v i i * R s a = R s a * unit v i i
    rw [ha, unit_mul_diagonal, diagonal_mul_unit]
  have h : Y ∈ ((conjugationDifference I₁ a).baseChange ℂ).ker := by
    apply LinearMap.mem_ker.mpr
    rw [conjugationDifference, LinearMap.baseChange_sub, LinearMap.sub_apply,
      LinearMap.baseChange_id]
    have hfix : complexGroupAdjoint I₁ a⁻¹ Y = Y := by
      apply (e s).injective
      change e s (complexGroupAdjoint I₁ a⁻¹ Y) = e s Y
      rw [conjugatedLieEquiv_adjoint D C, inv_inv, hY, mul_assoc, hcomm.eq, ← mul_assoc,
        ← map_mul, inv_mul_cancel, map_one, one_mul]
    exact sub_eq_zero.mpr hfix
  rw [Langlands.Algebra.BaseChangeEigenvectors.ker_baseChange] at h
  obtain ⟨d, hd⟩ := h
  refine ⟨d, ?_⟩
  rw [sliceTangent_eq_subtype D C a]
  change e s ((K(a).subtype.baseChange ℂ) d) = unit v i i
  rw [hd, hY]

private theorem matrixWeight_on_real_slice (a : G₁) (s : Mˣ) (X : K(a)) (v : I) (i : Fin n) :
    matrixSliceWeight (e s) (subspaceParameterProduct I₁ (G := G₁) K(a)) v i (1 ⊗ₜ[ℝ] X) =
      matrixConjugation s ((X.val : 𝔧) : M) v i i := by
  unfold matrixSliceWeight
  rw [sliceTangent_eq_subtype D C, LinearMap.comp_apply, LinearMap.baseChange_tmul]
  change matrixConjugation s
      (normOneMatrixComplexification D C (1 ⊗ₜ[ℝ] (X.val : 𝔧))) v i i = _
  rw [normOneMatrixComplexification_tmul, one_smul]

private theorem conjugated_slice_coordinates (a : G₁) (s : Mˣ) (c : I → Fin n → ℂ)
    (ha : R s a = fun v => Matrix.diagonal (c v)) (hc : ∀ v, Injective (c v)) (y : K(a)) :
    R s (a * subspaceParameterProduct I₁ K(a) y) = fun v => Matrix.diagonal fun i =>
      matrixSliceCoordinate (matrixSliceWeight (e s)
        (subspaceParameterProduct I₁ K(a)) v i) (c v i) y := by
  rw [map_mul, ha]
  have h : R s (subspaceParameterProduct I₁ K(a) y) =
      exp (matrixConjugation s ((y.val : 𝔧) : M)) := by
    change matrixConjugation s (ρ (subspaceParameterProduct I₁ K(a) y)) = _
    rw [harrisNormOneCommutingSliceExponential D C K(a) (slice_commute D C a s c ha hc)]
    exact (exp_units_conj s _).symm
  rw [h]
  funext v
  rw [Pi.mul_apply, Pi.coe_exp, conjugated_slice_diagonal D C a s c ha hc y v,
    Matrix.exp_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp]
  change c v i * exp (matrixConjugation s ((y.val : 𝔧) : M) v i i) =
    c v i * Complex.exp (matrixSliceWeight (e s) (subspaceParameterProduct I₁ K(a)) v i (1 ⊗ₜ[ℝ] y))
  rw [matrixWeight_on_real_slice D C, Complex.exp_eq_exp_ℂ]

private theorem conjugatedAdjoint_unit_of_diagonal (a : G₁) (s : Mˣ) (c : I → Fin n → ℂ)
    (ha : R s a = fun v => Matrix.diagonal (c v)) (v : I) (i j : Fin n) :
    c v j • complexGroupAdjoint I₁ a ((e s).symm (unit v i j)) =
      c v i • (e s).symm (unit v i j) := by
  have hscale : c v j • (R s a * unit v i j) = c v i • (unit v i j * R s a) := by
    rw [ha, diagonal_mul_unit, unit_mul_diagonal, smul_smul, smul_smul, mul_comm]
  apply (e s).injective
  rw [map_smul, map_smul]
  change c v j • e s (complexGroupAdjoint I₁ a ((e s).symm (unit v i j))) =
    c v i • e s ((e s).symm (unit v i j))
  rw [conjugatedLieEquiv_adjoint D C, LieEquiv.apply_symm_apply,
    ← smul_mul_assoc, hscale, smul_mul_assoc, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

set_option maxHeartbeats 1000000 in
/-- A diagonalized regular norm-one point has complex diagonal coordinate directions
on its real centralizer slice, and the slice satisfies the matrix radial identity. -/
def HarrisNormOneCartanRadialSliceStatement : Prop :=
  ∀ (a : G₁) (s : Mˣ) (c : I → Fin n → ℂ),
    (R s a = fun v => Matrix.diagonal (c v)) → (∀ v, Injective (c v)) →
    let χ := subspaceParameterProduct I₁ (G := G₁) K(a)
    let coordinate := fun v i => matrixSliceCoordinate (matrixSliceWeight (e s) χ v i) (c v i)
    (∀ y : K(a), R s (a * χ y) = fun v => Matrix.diagonal fun i => coordinate v i y) ∧
    ∃ d : I → Fin n → ℂ ⊗[ℝ] K(a),
      (∀ v i, e s ((sliceTangent χ).toLinearMap.baseChange ℂ (d v i)) = unit v i i) ∧
      ∀ x : K(a), (∀ v, Injective (fun i => coordinate v i x)) →
        ∀ f : ManifoldTestFunction I₁ G₁,
          (∀ᶠ y in 𝓝 x, IsConjugationInvariantNear (f : G₁ → ℂ) (a * χ y)) →
          let hχ := contMDiff_subspaceParameterProduct I₁ (G := G₁) K(a)
          let T := rightEnvelopingSliceEvaluation (fun y => a * χ y) (contMDiff_const.mul hχ) x f
          let A := fun v i => matrixSliceCoordinateGerm x (matrixSliceWeight (e s) χ v i) (c v i)
          let Δ := ∏ v, Matrix.det (Matrix.vandermonde (A v))
          ∀ v r, Δ * T (matrixSliceEnvelopingMap (e s) (Kostant.gel ℂ (fun _ : I => n) v r)) =
            matrixRadialSpectralEvaluation (fun i => (SmoothCartesianGerm.complexDirectional x
              (d v i)).toLinearMap)
              (fun i j => SmoothCartesianGerm.complexDirectional_commute x (d v i) (d v j))
              (matrixRadialPolynomialSymbol ℂ r) (Δ * T 1)

theorem harrisNormOneCartanRadialSlice : HarrisNormOneCartanRadialSliceStatement D C := by
  intro a s c ha hc
  let χ := subspaceParameterProduct I₁ (G := G₁) K(a)
  let hχ := contMDiff_subspaceParameterProduct I₁ (G := G₁) K(a)
  let coordinate := fun v i => matrixSliceCoordinate (matrixSliceWeight (e s) χ v i) (c v i)
  have hcoord (y : K(a)) : R s (a * χ y) = fun v => Matrix.diagonal fun i => coordinate v i y :=
    conjugated_slice_coordinates D C a s c ha hc y
  choose d hd using exists_slice_coordinate_direction D C a s c ha
  refine ⟨hcoord, d, hd, ?_⟩
  intro x hreg f hf
  have h₀ : χ 0 = 1 := subspaceParameterProduct_zero I₁ K(a)
  have hadd (y z : K(a)) : χ (y + z) = χ y * χ z :=
    harrisNormOneCommutingSlice_add D C K(a) (slice_commute D C a s c ha hc) y z
  have had := Filter.Eventually.of_forall (f := 𝓝 x)
    (fun y : K(a) => conjugatedAdjoint_unit_of_diagonal D C (a * χ y) s
      (fun v i => coordinate v i y) (hcoord y))
  exact matrixRadialSlice (e s) χ hχ a x c d h₀ hadd hd hreg had f hf

end Langlands.Shimura.KottwitzReal
