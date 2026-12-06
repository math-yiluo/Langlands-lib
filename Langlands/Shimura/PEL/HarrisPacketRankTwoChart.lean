import Langlands.Shimura.PEL.HarrisGKDeterminationGeometry
import Langlands.Shimura.Unitary.SimilitudePairChart
import Mathlib.Algebra.Lie.Sl2

/-! # The trace-zero directions in the rank-two Harris chart -/

noncomputable section

open Algebra TensorProduct Matrix NumberField
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.HarrisRankTwo

open AlgebraInvolution

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

def cartanMatrix : M := !![1, 0; 0, -1]

def raisingMatrix : M := !![0, 1; 0, 0]

def loweringMatrix : M := !![0, 0; 1, 0]

private theorem signature_eq_cartanMatrix : signatureMatrix 2 1 = cartanMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [signatureMatrix, cartanMatrix, Matrix.diagonal_apply]

private def traceZero {I : Type*} (X : M) : HarrisLieAlgebra 2 I :=
  HarrisLieAlgebra.mk 0 (fun _ => X)

private theorem triple_in_chart (I : Type*) [Nonempty I] :
    IsSl2Triple (traceZero (I := I) cartanMatrix) (traceZero raisingMatrix)
      (traceZero loweringMatrix) := by
  constructor
  · intro he
    have h := congrArg (fun x : HarrisLieAlgebra 2 I => x.matrices (Classical.choice ‹Nonempty I›) 0 0) he
    exact one_ne_zero (show (1 : ℂ) = 0 from h)
  · apply HarrisLieAlgebra.ext
    · change (0 : ℂ) * 0 - 0 * 0 = 0
      simp
    · funext τ
      ext i j
      change (raisingMatrix * loweringMatrix - loweringMatrix * raisingMatrix) i j = cartanMatrix i j
      fin_cases i <;> fin_cases j <;>
        norm_num [cartanMatrix, raisingMatrix, loweringMatrix,
          Matrix.mul_apply, Fin.sum_univ_two]
  · rw [two_nsmul]
    apply HarrisLieAlgebra.ext
    · change (0 : ℂ) * 0 - 0 * 0 = 0 + 0
      simp
    · funext τ
      ext i j
      change (cartanMatrix * raisingMatrix - raisingMatrix * cartanMatrix) i j =
        raisingMatrix i j + raisingMatrix i j
      fin_cases i <;> fin_cases j <;>
        norm_num [cartanMatrix, raisingMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [two_nsmul]
    apply HarrisLieAlgebra.ext
    · change (0 : ℂ) * 0 - 0 * 0 = -(0 + 0)
      simp
    · funext τ
      ext i j
      change (cartanMatrix * loweringMatrix - loweringMatrix * cartanMatrix) i j =
        -(loweringMatrix i j + loweringMatrix i j)
      fin_cases i <;> fin_cases j <;>
        norm_num [cartanMatrix, loweringMatrix, Matrix.mul_apply, Fin.sum_univ_two]

variable {E F A : Type*} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  (D : CentralSimpleUnitaryData E F A 2)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution 2 Φ)

local notation "I" => E →+* ℝ
local notation "B" => ℝ ⊗[ℚ] A
local notation "σ" => D.rationalInvolution
local notation "τ₀" => AlgebraInvolution.baseChange σ ℝ
local notation "ν" => AlgebraInvolution.lieMultiplier τ₀ D.injective_algebraMap_real
local notation "𝔤" => D.complexLieAlgebra
local notation "𝔤₀" => D.realLieAlgebra
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "mchart" => D.realMatrixEquiv C
local notation "lchart" => D.complexLieChartEquiv C

/-- The diagonal trace-zero direction in the complexified Lie algebra. -/
def cartan : 𝔤 := (lchart).symm (traceZero cartanMatrix)

/-- The upper off-diagonal direction in the complexified Lie algebra. -/
def raising : 𝔤 := (lchart).symm (traceZero raisingMatrix)

/-- The lower off-diagonal direction in the complexified Lie algebra. -/
def lowering : 𝔤 := (lchart).symm (traceZero loweringMatrix)

theorem triple : IsSl2Triple (cartan D C) (raising D C) (lowering D C) := by
  let : Nonempty I := ⟨C.distinguished⟩
  have t := triple_in_chart I
  constructor
  · intro h
    apply t.h_ne_zero
    simpa [cartan] using congrArg lchart h
  · apply (lchart).injective
    simpa [cartan, raising, lowering] using t.lie_e_f
  · apply (lchart).injective
    simpa [cartan, raising] using t.lie_h_e_nsmul
  · apply (lchart).injective
    simpa [cartan, lowering] using t.lie_h_f_nsmul

variable (hone : ∀ τ : E →+* ℝ, τ = C.distinguished)

private def scalarDirection (c b : ℂ) : 𝔤 :=
  (lchart).symm (HarrisLieAlgebra.mk c (fun _ => b • (1 : M)))

private theorem scalarDirection_lie (c b : ℂ) (X : 𝔤) :
    ⁅scalarDirection D C c b, X⁆ = 0 := by
  apply (lchart).injective
  rw [LieHom.map_lie, map_zero, LieEquiv.coe_toLieHom, scalarDirection, LieEquiv.apply_symm_apply]
  apply HarrisLieAlgebra.ext
  · change c * (lchart X).factor - (lchart X).factor * c = 0
    rw [mul_comm c, sub_self]
  · funext τ
    change (b • (1 : M)) * (lchart X).matrices τ - (lchart X).matrices τ * (b • (1 : M)) = 0
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, sub_self]

include hone in
/-- In the single-place chart every Lie element is a sum of the three trace-zero
 directions and a central direction. -/
theorem exists_traceZero_add_central (X : 𝔤) : ∃ a b c : ℂ, ∃ Z : 𝔤,
    (∀ Y : 𝔤, ⁅Z, Y⁆ = 0) ∧
      X = a • cartan D C + b • raising D C + c • lowering D C + Z := by
  let M₀ := (lchart X).matrices C.distinguished
  let a := (M₀ 0 0 - M₀ 1 1) / 2
  let b := (M₀ 0 0 + M₀ 1 1) / 2
  refine ⟨a, M₀ 0 1, M₀ 1 0, scalarDirection D C (lchart X).factor b,
    scalarDirection_lie D C _ _, ?_⟩
  apply (lchart).injective
  simp only [LieEquiv.coe_toLieHom, map_add, map_smul, cartan, raising, lowering, scalarDirection,
    LieEquiv.apply_symm_apply]
  apply HarrisLieAlgebra.ext
  · change (lchart X).factor = a * 0 + M₀ 0 1 * 0 + M₀ 1 0 * 0 + (lchart X).factor
    simp
  · funext τ
    rw [hone τ]
    ext i j
    change M₀ i j = a * cartanMatrix i j + M₀ 0 1 * raisingMatrix i j +
      M₀ 1 0 * loweringMatrix i j + b * (1 : M) i j
    fin_cases i <;> fin_cases j <;>
      norm_num [cartanMatrix, raisingMatrix, loweringMatrix, Matrix.one_apply, a, b] <;> ring

include hone in
private theorem skew_add_eq (X : M) (hX : cartanMatrix * star X * cartanMatrix = -X) :
    (mchart).symm (fun _ => X) + τ₀ ((mchart).symm (fun _ => X)) = algebraMap ℝ B 0 := by
  apply (mchart).injective
  rw [map_add, D.realMatrixEquiv_involution C, (mchart).apply_symm_apply, map_zero, map_zero]
  funext τ
  rw [hone τ, Pi.add_apply]
  change X + signatureAdjoint 2 (if C.distinguished = C.distinguished then 2 - 1 else 2) X = 0
  rw [ite_eq_left rfl]
  change X + signatureMatrix 2 1 * star X * signatureMatrix 2 1 = 0
  rw [signature_eq_cartanMatrix, hX, add_neg_cancel]

private def skewDirection (X : M) (hX : cartanMatrix * star X * cartanMatrix = -X) : 𝔤₀ :=
  ⟨(mchart).symm (fun _ => X), 0, skew_add_eq D C hone X hX⟩

private theorem skewDirection_multiplier (X : M) (hX : cartanMatrix * star X * cartanMatrix = -X) :
    ν (skewDirection D C hone X hX) = 0 :=
  (τ₀).lieMultiplier_eq D.injective_algebraMap_real _ (skew_add_eq D C hone X hX)

private theorem skewDirection_chart (X : M) (hX : cartanMatrix * star X * cartanMatrix = -X) :
    lchart ((1 : ℂ) ⊗ₜ[ℝ] skewDirection D C hone X hX) = traceZero X := by
  rw [D.complexLieChartEquiv_tmul C, one_smul, skewDirection_multiplier, Complex.ofReal_zero]
  unfold skewDirection traceZero
  rw [(mchart).apply_symm_apply]

private theorem compact_matrix_skew :
    cartanMatrix * star (Complex.I • cartanMatrix) * cartanMatrix = -(Complex.I • cartanMatrix) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.smul_apply, Matrix.neg_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [cartanMatrix, Complex.conj_I]

private theorem root_sum_matrix_skew :
    cartanMatrix * star (raisingMatrix + loweringMatrix) * cartanMatrix = -(raisingMatrix + loweringMatrix) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.add_apply, Matrix.neg_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [cartanMatrix, raisingMatrix, loweringMatrix]

private theorem root_diff_matrix_skew :
    cartanMatrix * star (Complex.I • (raisingMatrix - loweringMatrix)) * cartanMatrix =
      -(Complex.I • (raisingMatrix - loweringMatrix)) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.smul_apply, Matrix.neg_apply,
    Matrix.sub_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [cartanMatrix, raisingMatrix, loweringMatrix, Complex.conj_I]

/-- The real compact direction corresponding to `i h`. -/
def compactDirection : LinearMap.ker ν :=
  ⟨skewDirection D C hone _ compact_matrix_skew,
    LinearMap.mem_ker.mpr (skewDirection_multiplier D C hone _ compact_matrix_skew)⟩

/-- The real direction corresponding to `e + f`. -/
def rootSumDirection : LinearMap.ker ν :=
  ⟨skewDirection D C hone _ root_sum_matrix_skew,
    LinearMap.mem_ker.mpr (skewDirection_multiplier D C hone _ root_sum_matrix_skew)⟩

/-- The real direction corresponding to `i (e - f)`. -/
def rootDiffDirection : LinearMap.ker ν :=
  ⟨skewDirection D C hone _ root_diff_matrix_skew,
    LinearMap.mem_ker.mpr (skewDirection_multiplier D C hone _ root_diff_matrix_skew)⟩

theorem compactDirection_tmul : (1 : ℂ) ⊗ₜ[ℝ] (compactDirection D C hone).val =
    Complex.I • cartan D C := by
  apply (lchart).injective
  simp only [LieEquiv.coe_toLieHom]
  change lchart ((1 : ℂ) ⊗ₜ[ℝ] skewDirection D C hone _ compact_matrix_skew) = _
  rw [skewDirection_chart, map_smul, cartan, LieEquiv.apply_symm_apply]
  exact HarrisLieAlgebra.ext (by change (0 : ℂ) = Complex.I * 0; simp) rfl

theorem rootSumDirection_tmul : (1 : ℂ) ⊗ₜ[ℝ] (rootSumDirection D C hone).val =
    raising D C + lowering D C := by
  apply (lchart).injective
  simp only [LieEquiv.coe_toLieHom]
  change lchart ((1 : ℂ) ⊗ₜ[ℝ] skewDirection D C hone _ root_sum_matrix_skew) = _
  rw [skewDirection_chart, map_add, raising, lowering,
    LieEquiv.apply_symm_apply, LieEquiv.apply_symm_apply]
  exact HarrisLieAlgebra.ext (by change (0 : ℂ) = 0 + 0; simp) rfl

theorem rootDiffDirection_tmul : (1 : ℂ) ⊗ₜ[ℝ] (rootDiffDirection D C hone).val =
    Complex.I • (raising D C - lowering D C) := by
  apply (lchart).injective
  simp only [LieEquiv.coe_toLieHom]
  change lchart ((1 : ℂ) ⊗ₜ[ℝ] skewDirection D C hone _ root_diff_matrix_skew) = _
  rw [skewDirection_chart, map_smul, map_sub, raising, lowering,
    LieEquiv.apply_symm_apply, LieEquiv.apply_symm_apply]
  exact HarrisLieAlgebra.ext (by change (0 : ℂ) = Complex.I * (0 - 0); simp) rfl

include hone in
private theorem hom_is_diagonal (z : ℂ) (τ : I) :
    mchart (D.kottwitzRealHom C z) τ =
      Matrix.diagonal (fun i => if i.val < 1 then z else star z) := by
  rw [D.realMatrixEquiv_kottwitzRealHom C]
  change correctedComplexHom 2 (if τ = C.distinguished then 2 - 1 else 2) (star z) = _
  rw [hone τ, ite_eq_left rfl, correctedComplexHom_apply, star_star]

/-- The actual curve of the compact Cartan is in the Harris centralizer. -/
theorem exp_compactDirection_mem (t : ℝ) :
    D.pointsExp C (t • (compactDirection D C hone).val) ∈ D.archimedeanCentralizer C := by
  apply D.pointsExp_mem_archimedeanCentralizer
  apply (D.archimedeanCentralizerLie C).smul_mem
  intro z
  apply (mchart).injective
  simp only [_root_.map_mul, compactDirection, skewDirection, (mchart).apply_symm_apply]
  funext τ
  rw [Pi.mul_apply, Pi.mul_apply, hom_is_diagonal D C hone]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cartanMatrix, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.smul_apply,
      Fin.sum_univ_two, mul_comm]

private def pointChart (g : G) : I → M := mchart (g.val.1 : B)

private theorem pointChart_mul (g k : G) :
    pointChart D C (g * k) = pointChart D C g * pointChart D C k :=
  (mchart).map_mul _ _

private theorem pointChart_one : pointChart D C (1 : G) = 1 :=
  (mchart).map_one

private theorem adjoint_chart_matrices (g : G) (X : 𝔤) :
    (lchart (D.complexAdjoint g X)).matrices =
      pointChart D C g * (lchart X).matrices * pointChart D C g⁻¹ := by
  rw [D.complexLieChartEquiv_complexAdjoint C, matrices_harrisAd]
  rfl

private theorem adjoint_chart_factor (g : G) (X : 𝔤) :
    (lchart (D.complexAdjoint g X)).factor = (lchart X).factor := by
  rw [D.complexLieChartEquiv_complexAdjoint C, harrisAd_apply]
  change 1 * (lchart X).factor * 1 = _
  simp

private theorem cartan_chart : lchart (cartan D C) = traceZero cartanMatrix :=
  (lchart).apply_symm_apply _

include hone in
/-- Every compact-group element preserves the diagonal trace-zero direction. -/
theorem adjoint_cartan_of_mem (k : D.archimedeanCentralizer C) :
    D.complexAdjoint k.val (cartan D C) = cartan D C := by
  have hk := (D.realSimilitudesEquiv_mem_harrisKInfinity C k.val).2 k.property
  have hc := harrisKInfinity_commute 2 I C.distinguished hk
  change pointChart D C k.val C.distinguished * signatureMatrix 2 1 =
    signatureMatrix 2 1 * pointChart D C k.val C.distinguished at hc
  rw [signature_eq_cartanMatrix] at hc
  have hcomm : pointChart D C k.val * (fun _ => cartanMatrix) =
      (fun _ => cartanMatrix) * pointChart D C k.val := by
    funext τ
    simpa only [Pi.mul_apply, hone τ] using hc
  apply (lchart).injective
  simp only [LieEquiv.coe_toLieHom]
  apply HarrisLieAlgebra.ext
  · exact adjoint_chart_factor D C k.val _
  · simp only [adjoint_chart_matrices D C, cartan_chart D C, traceZero, HarrisLieAlgebra.matrices_mk]
    rw [hcomm, mul_assoc, ← pointChart_mul D C, mul_inv_cancel, pointChart_one D C, mul_one]

private def swapMatrix : M := raisingMatrix + loweringMatrix

private theorem swapMatrix_sq : swapMatrix * swapMatrix = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> norm_num [swapMatrix, raisingMatrix, loweringMatrix, Matrix.one_apply]

private def swapUnit : ((I → M))ˣ where
  val := fun _ => swapMatrix
  inv := fun _ => swapMatrix
  val_inv := funext fun _ => swapMatrix_sq
  inv_val := funext fun _ => swapMatrix_sq

private def realSwapUnit : Bˣ := Units.map (mchart).symm.toMonoidHom (swapUnit (E := E))

/-- The point that exchanges the two coordinate axes and has multiplier `-1`. -/
def swapPoint : G :=
  ⟨(realSwapUnit D C, -1), (τ₀).mem_similitudes_iff _ |>.mpr (by
    change (realSwapUnit D C : B) * τ₀ (realSwapUnit D C : B) = algebraMap ℝ B (-1)
    have h := skew_add_eq D C hone swapMatrix root_sum_matrix_skew
    rw [map_zero] at h
    change (realSwapUnit D C : B) + τ₀ (realSwapUnit D C : B) = 0 at h
    rw [eq_neg_of_add_eq_zero_right h, mul_neg, map_neg]
    congr 1
    apply (mchart).injective
    change mchart ((mchart).symm _ * (mchart).symm _) = mchart 1
    simp only [_root_.map_mul, (mchart).apply_symm_apply, _root_.map_one]
    exact funext fun _ => swapMatrix_sq)⟩

@[simp] theorem swapPoint_multiplier : KottwitzReal.multiplier σ (swapPoint D C hone) = -1 := rfl

@[simp] theorem swapPoint_inv : (swapPoint D C hone)⁻¹ = swapPoint D C hone := by
  apply (τ₀).underlyingUnit_injective D.injective_algebraMap_real
  apply Units.ext
  change ((realSwapUnit D C)⁻¹ : Bˣ).val = (realSwapUnit D C).val
  rfl

private theorem swapPoint_chart : pointChart D C (swapPoint D C hone) = fun _ => swapMatrix :=
  (mchart).apply_symm_apply _

private theorem swap_mul_diagonal (a b : ℂ) :
    swapMatrix * Matrix.diagonal ![a, b] = Matrix.diagonal ![b, a] * swapMatrix := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    norm_num [swapMatrix, raisingMatrix, loweringMatrix, Matrix.diagonal_apply]

/-- Conjugation by the swap exchanges the diagonal entries at every place. -/
theorem pointMatrices_swap_conj_diagonal {g : G} {d : I → Fin 2 → ℂ}
    (hg : ∀ τ, KottwitzReal.pointMatrices D C g τ = Matrix.diagonal (d τ)) (τ : I) :
    KottwitzReal.pointMatrices D C (swapPoint D C hone * g * swapPoint D C hone) τ =
      Matrix.diagonal (fun j => d τ (Equiv.swap 0 1 j)) := by
  change pointChart D C (swapPoint D C hone * g * swapPoint D C hone) τ = _
  have h : pointChart D C g τ = Matrix.diagonal (d τ) := hg τ
  rw [pointChart_mul, pointChart_mul, swapPoint_chart]
  simp only [Pi.mul_apply, h]
  have hd : d τ = ![d τ 0, d τ 1] := by
    funext j
    fin_cases j <;> rfl
  have hs : (fun j => d τ (Equiv.swap 0 1 j)) = ![d τ 1, d τ 0] := by
    funext j
    fin_cases j <;> simp
  have hmul : swapMatrix * Matrix.diagonal (d τ) = Matrix.diagonal ![d τ 1, d τ 0] * swapMatrix :=
    (congrArg (fun z => swapMatrix * Matrix.diagonal z) hd).trans (swap_mul_diagonal (d τ 0) (d τ 1))
  rw [hmul, hs, mul_assoc, swapMatrix_sq, mul_one]

include hone in
private theorem swap_mul_realHom (z : ℂ) :
    pointChart D C (swapPoint D C hone) * mchart (D.kottwitzRealHom C z) =
      mchart (D.kottwitzRealHom C (star z)) * pointChart D C (swapPoint D C hone) := by
  rw [swapPoint_chart D C hone]
  funext τ
  rw [Pi.mul_apply, Pi.mul_apply, hom_is_diagonal D C hone, hom_is_diagonal D C hone, star_star]
  have hd (a b : ℂ) : (fun i : Fin 2 => if i.val < 1 then a else b) = ![a, b] := by
    funext i
    fin_cases i <;> rfl
  rw [hd, hd]
  exact swap_mul_diagonal z (star z)

/-- Conjugating by the negative similitude preserves the Harris centralizer. -/
theorem swap_conjugate_mem (k : D.archimedeanCentralizer C) :
    swapPoint D C hone * k.val * swapPoint D C hone ∈ D.archimedeanCentralizer C := by
  rw [D.mem_archimedeanCentralizer_iff C]
  intro z
  have hk := (D.mem_archimedeanCentralizer_iff C k.val).1 k.property (star z)
  have hk' : pointChart D C k.val * mchart (D.kottwitzRealHom C (star z)) =
      mchart (D.kottwitzRealHom C (star z)) * pointChart D C k.val := by
    simpa only [pointChart, _root_.map_mul] using congrArg mchart hk
  apply (mchart).injective
  rw [_root_.map_mul, _root_.map_mul]
  change pointChart D C (swapPoint D C hone * k.val * swapPoint D C hone) *
    mchart (D.kottwitzRealHom C z) =
      mchart (D.kottwitzRealHom C z) *
        pointChart D C (swapPoint D C hone * k.val * swapPoint D C hone)
  rw [pointChart_mul, pointChart_mul, mul_assoc, swap_mul_realHom D C hone z, ← mul_assoc,
    mul_assoc (pointChart D C (swapPoint D C hone)), hk', ← mul_assoc,
    swap_mul_realHom D C hone (star z), star_star]
  simp only [mul_assoc]

/-- The negative similitude reverses the compact Cartan. -/
theorem swap_adjoint_cartan :
    D.complexAdjoint (swapPoint D C hone) (cartan D C) = -cartan D C := by
  have hm : swapMatrix * cartanMatrix * swapMatrix = -cartanMatrix := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [swapMatrix, cartanMatrix, raisingMatrix, loweringMatrix]
  apply (lchart).injective
  simp only [LieEquiv.coe_toLieHom]
  apply HarrisLieAlgebra.ext
  · rw [adjoint_chart_factor D C, map_neg, cartan_chart D C]
    change (0 : ℂ) = -0
    simp
  · rw [adjoint_chart_matrices D C, swapPoint_inv, swapPoint_chart D C hone,
      map_neg, cartan_chart D C]
    exact funext fun _ => hm

/-- A square-zero real direction in the trace-zero factor. -/
def nilpotentDirection : LinearMap.ker ν := compactDirection D C hone + rootSumDirection D C hone

theorem nilpotentDirection_tmul : (1 : ℂ) ⊗ₜ[ℝ] (nilpotentDirection D C hone).val =
    Complex.I • cartan D C + (raising D C + lowering D C) := by
  change (1 : ℂ) ⊗ₜ[ℝ] ((compactDirection D C hone).val + (rootSumDirection D C hone).val) = _
  rw [tmul_add, compactDirection_tmul, rootSumDirection_tmul]

section Exponential

open scoped Matrix.Norms.Operator

local instance : Fintype I := Fintype.ofFinite I

private theorem exp_of_square_zero {ι : Type*} [Fintype ι] (Y : ι → M) (hY : Y * Y = 0) :
    NormedSpace.exp Y = 1 + Y := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  change (∑' n : ℕ, (↑n.factorial : ℝ)⁻¹ • Y ^ n) = 1 + Y
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro j hj
    have hle : 2 ≤ j := Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [pow_add, pow_two, hY, zero_mul, smul_zero]

/-- The upper off-diagonal entry along the square-zero exponential is its real parameter. -/
theorem exp_nilpotentDirection_entry (t : ℝ) :
    mchart ((D.pointsExp C (t • (nilpotentDirection D C hone).val)).val.1 : B)
      C.distinguished 0 1 = (t : ℂ) := by
  let Y : M := Complex.I • cartanMatrix + swapMatrix
  have hY : Y * Y = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [Y, cartanMatrix, swapMatrix, raisingMatrix, loweringMatrix, Matrix.smul_apply,
        Complex.I_mul_I]
  have he : mchart ((nilpotentDirection D C hone).val : B) = fun _ => Y := by
    change mchart ((mchart).symm _ + (mchart).symm _) = _
    rw [_root_.map_add, (mchart).apply_symm_apply, (mchart).apply_symm_apply]
    rfl
  change mchart (D.realExp C ((t • (nilpotentDirection D C hone).val : 𝔤₀) : B))
    C.distinguished 0 1 = _
  rw [D.realMatrixEquiv_realExp C]
  change NormedSpace.exp (mchart (t • ((nilpotentDirection D C hone).val : B))) C.distinguished 0 1 = _
  rw [map_smul, he, exp_of_square_zero (t • fun _ => Y)]
  · change ((1 : M) + t • Y) 0 1 = _
    simp [Y, swapMatrix, raisingMatrix, loweringMatrix, cartanMatrix]
  · funext τ
    change (t • Y) * (t • Y) = 0
    rw [smul_mul_assoc, mul_smul_comm, hY, smul_zero, smul_zero]

end Exponential

end Langlands.Shimura.HarrisRankTwo
