import Langlands.Shimura.PEL.HarrisActualWittCasimir
import Langlands.Shimura.PEL.HarrisRankOneRealTwist
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! # The real split parameter for the Harris line stabilizer -/

noncomputable section

open Algebra NumberField
open Langlands.Algebra.RankOneMatrix
open scoped Classical TensorProduct Matrix Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution

variable {r : ℕ}

local notation "a" => (0 : Fin (r + 2))
local notation "b" => Fin.last (r + 1)
local notation "M" => Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ
local notation "hab" => harrisWitt_indices_ne r

private theorem wittConjugation_mulVec (X : M) (x : Fin (r + 2) → ℂ) :
    wittConjugation hab X *ᵥ wittBasis hab x = wittBasis hab (X *ᵥ x) := by
  change Matrix.toLinAlgEquiv' (Matrix.toLinAlgEquiv'.symm
    ((wittBasis hab).conjAlgEquiv ℂ (Matrix.toLinAlgEquiv' X))) (wittBasis hab x) = _
  simp only [AlgEquiv.apply_symm_apply, LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, Matrix.toLinAlgEquiv'_apply]

private theorem wittConjugation_splitElement :
    wittConjugation hab (splitElement a b) = Matrix.single a b 1 + Matrix.single b a 1 := by
  apply Matrix.toLinAlgEquiv'.injective
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (wittBasis hab).surjective y
  simp only [Matrix.toLinAlgEquiv'_apply, wittConjugation_mulVec, splitElement,
    Matrix.add_mulVec, Matrix.single_mulVec]
  funext i
  by_cases ha : i = a
  · subst i
    simp [wittBasis, hab, Ne.symm hab, Matrix.mulVec_diagonal, sub_eq_add_neg]
  by_cases hb : i = b
  · subst i
    simp [wittBasis, hab, Ne.symm hab, Matrix.mulVec_diagonal, sub_eq_add_neg]
  simp [wittBasis, weight, ha, hb, Matrix.mulVec_diagonal]

private theorem signatureAdjoint_wittSplit :
    signatureAdjoint (r + 2) (r + 1) (wittConjugation hab (splitElement a b)) =
      -wittConjugation hab (splitElement a b) := by
  rw [wittConjugation_splitElement]
  change signatureMatrix (r + 2) (r + 1) *
    (Matrix.single a b (1 : ℂ) + Matrix.single b a 1).conjTranspose *
    signatureMatrix (r + 2) (r + 1) = _
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_single, Matrix.conjTranspose_single]
  ext i j
  simp only [signatureMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply,
    Matrix.add_apply, Matrix.single_apply, star_one]
  by_cases hi : i = a
  · subst i
    by_cases hj : j = b
    · subst j
      simp [hab, Ne.symm hab]
    · simp [Ne.symm hj, Ne.symm hab]
  · by_cases hj : j = a
    · subst j
      by_cases hb : i = b
      · subst i
        simp [hab, Ne.symm hab]
      · simp [Ne.symm hi, Ne.symm hb]
    · simp [Ne.symm hi, Ne.symm hj]

private theorem wittBasis_first :
    wittBasis hab (Pi.single a (1 : ℂ)) = harrisIsotropicColumn (Nat.succ_pos r) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [wittBasis, Ne.symm hab]
  · have hb : (j.castSucc : Fin (r + 2)) ≠ b := Fin.castSucc_ne_last j
    by_cases hj : j = 0
    · subst j
      simp [wittBasis, harrisIsotropicColumn]
    · have ha : (j.castSucc : Fin (r + 2)) ≠ a :=
        fun h => hj (Fin.ext (congrArg (fun i : Fin (r + 2) => i.val) h))
      simp [wittBasis, harrisIsotropicColumn, ha, hb, hj]

private theorem exp_wittSplit_mulVec (t : ℝ) :
    NormedSpace.exp (t • wittConjugation hab (splitElement a b)) *ᵥ
      harrisIsotropicColumn (Nat.succ_pos r) =
        Complex.exp (t : ℂ) • harrisIsotropicColumn (Nat.succ_pos r) := by
  let e := wittConjugation hab
  have he : Continuous e := e.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  rw [← wittBasis_first (r := r)]
  change NormedSpace.exp (t • e (splitElement a b)) *ᵥ wittBasis hab (Pi.single a (1 : ℂ)) = _
  have hsmul : e (t • splitElement a b) = t • e (splitElement a b) :=
    e.toLinearMap.map_smul_of_tower t _
  have hexp := NormedSpace.map_exp e he (t • splitElement a b)
  rw [← hsmul, ← hexp]
  rw [show e = wittConjugation hab from rfl, wittConjugation_mulVec, ← map_smul]
  congr 1
  rw [splitElement, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  funext i
  rw [Matrix.mulVec_diagonal]
  by_cases hi : i = a
  · subst i
    simp [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.real_smul]
  · simp [Pi.single_eq_of_ne hi]

variable {E F A : Type*} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "τ" => D.rationalInvolution.baseChange ℝ
local notation "Places" => E →+* ℝ
local notation "B" => (ℝ ⊗[ℚ] A)
local notation "d" => C.distinguished
local notation "e" => C.realSimilitudesEquiv D.totallyRealBasis
local notation "hr" => Nat.succ_pos r
local notation "P" => harrisRealIsotropicLineStabilizer D C hr

local notation "ν" => (τ).lieMultiplier D.injective_algebraMap_real

private def splitMatrices : Places → M :=
  Pi.single d (wittConjugation hab (splitElement a b))

omit [NumberField E] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
private theorem splitMatrices_add_involution :
    splitMatrices D C + harrisArchimedeanInvolution (r + 2) Places d (splitMatrices D C) = 0 := by
  funext i
  change splitMatrices D C i +
    signatureAdjoint (r + 2) (if i = d then r + 2 - 1 else r + 2) (splitMatrices D C i) = 0
  by_cases hi : i = d
  · subst i
    simp [splitMatrices, signatureAdjoint_wittSplit]
  · simp [splitMatrices, hi, AlgebraInvolution.apply_zero]

private theorem splitMatrices_pullback_add_involution :
    let X := (D.realMatrixEquiv C).symm (splitMatrices D C)
    X + τ X = algebraMap ℝ B 0 := by
  let X := (D.realMatrixEquiv C).symm (splitMatrices D C)
  change X + τ X = _
  apply (D.realMatrixEquiv C).injective
  rw [map_add, D.realMatrixEquiv_involution C, AlgEquiv.commutes, map_zero]
  simpa only [X, AlgEquiv.apply_symm_apply] using splitMatrices_add_involution D C

/-- The real split generator whose distinguished Witt matrix is
`diag(1, 0, ..., 0, -1)`. It has multiplier differential zero. -/
def harrisRealSplitGenerator : D.realLieAlgebra :=
  ⟨(D.realMatrixEquiv C).symm (splitMatrices D C), 0,
    splitMatrices_pullback_add_involution D C⟩

private theorem harrisRealSplitGenerator_lieMultiplier :
    ν (harrisRealSplitGenerator D C) = 0 :=
  (τ).lieMultiplier_eq D.injective_algebraMap_real (harrisRealSplitGenerator D C)
    (splitMatrices_pullback_add_involution D C)

theorem harrisRealSplitGenerator_complex :
    ((1 : ℂ) ⊗ₜ[ℝ] harrisRealSplitGenerator D C) = D.harrisActualWittLie C (splitElement a b) := by
  apply (D.complexLieChartEquiv C).injective
  change D.complexLieChartEquiv C ((1 : ℂ) ⊗ₜ[ℝ] harrisRealSplitGenerator D C) =
    D.complexLieChartEquiv C (D.harrisActualWittLie C (splitElement a b))
  rw [D.complexLieChartEquiv_tmul C, one_smul]
  change HarrisLieAlgebra.mk (ν (harrisRealSplitGenerator D C) : ℂ)
    (D.realMatrixEquiv C (harrisRealSplitGenerator D C)) =
      D.complexLieChartEquiv C ((D.complexLieChartEquiv C).symm
        (harrisWittLie d r (splitElement a b)))
  rw [LieEquiv.apply_symm_apply, harrisRealSplitGenerator_lieMultiplier, Complex.ofReal_zero]
  exact HarrisLieAlgebra.ext (by rfl) ((D.realMatrixEquiv C).apply_symm_apply _)

theorem harrisRealSplitExp_multiplier (t : ℝ) :
    Points.multiplier σ ℝ (D.pointsExp C (t • harrisRealSplitGenerator D C)) = 1 := by
  apply Units.ext
  change Real.exp (ν (t • harrisRealSplitGenerator D C)) = 1
  rw [map_smul, harrisRealSplitGenerator_lieMultiplier, smul_zero, Real.exp_zero]

private theorem harrisRealSplitExp_mulVec (t : ℝ) :
    (harrisMatrixAt d (e (D.pointsExp C (t • harrisRealSplitGenerator D C))) : M) *ᵥ
      harrisIsotropicColumn hr = Complex.exp (t : ℂ) • harrisIsotropicColumn hr := by
  change D.realMatrixEquiv C (D.realExp C (t • (harrisRealSplitGenerator D C : B))) d *ᵥ
    harrisIsotropicColumn hr = _
  rw [D.realMatrixEquiv_realExp C, map_smul, Pi.exp_def]
  change NormedSpace.exp (t • D.realMatrixEquiv C
    ((D.realMatrixEquiv C).symm (splitMatrices D C)) d) *ᵥ harrisIsotropicColumn hr = _
  rw [AlgEquiv.apply_symm_apply]
  simpa only [splitMatrices, Pi.single_eq_same] using exp_wittSplit_mulVec (r := r) t

/-- The exponential of the real split generator as a point of the line stabilizer. -/
def harrisRealSplitPoint (t : ℝ) : P := by
  refine ⟨D.pointsExp C (t • harrisRealSplitGenerator D C), ?_⟩
  change e (D.pointsExp C (t • harrisRealSplitGenerator D C)) ∈ harrisIsotropicLineStabilizer hr
  exact (mem_harrisIsotropicLineStabilizer_iff hr _).mpr
    ⟨Units.mk0 _ (Complex.exp_ne_zero _), harrisRealSplitExp_mulVec D C t⟩

private theorem harrisRealSplitPoint_logModulus (t : ℝ) :
    harrisIsotropicLineLogModulus hr
      (⟨e (harrisRealSplitPoint D C t : G), (harrisRealSplitPoint D C t).property⟩ :
        harrisIsotropicLineStabilizer hr) = t := by
  let p : harrisIsotropicLineStabilizer hr :=
    ⟨e (harrisRealSplitPoint D C t : G), (harrisRealSplitPoint D C t).property⟩
  have hline :=
    (harrisIsotropicLineCharacter_smul hr p).symm.trans (harrisRealSplitExp_mulVec D C t)
  have hchar : (harrisIsotropicLineCharacter hr p : ℂ) = Complex.exp (t : ℂ) := by
    simpa only [Pi.smul_apply, smul_eq_mul, harrisIsotropicColumn_last, mul_one] using
      congrFun hline b
  have hmult : (harrisArchimedeanInvolution (r + 2) Places d).multiplier (p : _) = 1 :=
    (C.realSimilitudesEquiv_multiplier D.totallyRealBasis _).trans
      (harrisRealSplitExp_multiplier D C t)
  change harrisIsotropicLineLogModulus hr p = t
  rw [harrisIsotropicLineLogModulus, hchar, hmult, Complex.norm_exp, Complex.ofReal_re, Real.log_exp]
  simp

theorem harrisRealSplitPoint_logWeight (t : ℝ) :
    harrisRealRankOneLogWeight D C hr (harrisRealSplitPoint D C t : G) = t :=
  (harrisRankOneCompactLogWeight_on_stabilizer hr
    ⟨e (harrisRealSplitPoint D C t : G), (harrisRealSplitPoint D C t).property⟩).trans
      (harrisRealSplitPoint_logModulus D C t)

theorem harrisRealSplitPoint_twist (s : ℂ) (t : ℝ) :
    (harrisRealRankOneTwist D C hr s (harrisRealSplitPoint D C t) : ℂ) =
      Complex.exp (s * (t : ℂ)) := by
  change Complex.exp (s * (harrisIsotropicLineLogModulus hr
    ⟨e (harrisRealSplitPoint D C t : G), (harrisRealSplitPoint D C t).property⟩ : ℂ)) = _
  rw [harrisRealSplitPoint_logModulus]

/-- The split exponential matches the actual Witt Lie direction, has multiplier
one, and evaluates the relative induction twist on its usual exponential scale. -/
def HarrisRealSplitParameterStatement : Prop :=
  ((1 : ℂ) ⊗ₜ[ℝ] harrisRealSplitGenerator D C) = D.harrisActualWittLie C (splitElement a b) ∧
    ∀ t : ℝ,
      Points.multiplier σ ℝ (D.pointsExp C (t • harrisRealSplitGenerator D C)) = 1 ∧
        harrisRealRankOneLogWeight D C hr (harrisRealSplitPoint D C t : G) = t ∧
        ∀ s : ℂ, (harrisRealRankOneTwist D C hr s (harrisRealSplitPoint D C t) : ℂ) =
          Complex.exp (s * (t : ℂ))

theorem harrisRealSplitParameter : HarrisRealSplitParameterStatement D C :=
  ⟨harrisRealSplitGenerator_complex D C, fun t => ⟨harrisRealSplitExp_multiplier D C t,
    harrisRealSplitPoint_logWeight D C t, fun s => harrisRealSplitPoint_twist D C s t⟩⟩

end Langlands.Shimura.KottwitzReal
