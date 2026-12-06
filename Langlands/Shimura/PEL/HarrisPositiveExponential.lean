import Langlands.Shimura.PEL.HarrisRealSplitParameter

/-! # Positive Lie directions of the actual Harris line stabilizer -/

noncomputable section

open Algebra NumberField Matrix
open Langlands.Algebra.RankOneMatrix
open scoped Classical TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type*} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)

local notation "a" => (0 : Fin (r + 2))
local notation "b" => Fin.last (r + 1)
local notation "Mat" => Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ
local notation "hab" => harrisWitt_indices_ne r
local notation "hr" => Nat.succ_pos r
local notation "X" => harrisRealSplitGenerator D C
local notation "B" => ℝ ⊗[ℚ] A
local notation "place" => C.distinguished
local notation "e" => D.realMatrixEquiv C
local notation "chart" => C.realSimilitudesEquiv D.totallyRealBasis
local notation "σ" => D.rationalInvolution
local notation "ν" => (D.rationalInvolution.baseChange ℝ).lieMultiplier D.injective_algebraMap_real
local notation "G" => Points σ ℝ
local notation "P" => harrisRealIsotropicLineStabilizer D C hr
local notation "col" => harrisIsotropicColumn hr

/-- A real Lie direction in a positive eigenspace of the split generator. -/
def HarrisRealPositiveDirection (Y : D.realLieAlgebra) : Prop :=
  ∃ k : ℝ, 0 < k ∧ ⁅X, Y⁆ = k • Y

private theorem harrisRealSplitMatrix :
    e (X : B) place = wittConjugation hab (splitElement a b) := by
  have h := congrArg (fun Z : D.complexLieAlgebra => (D.complexLieChartEquiv C Z).matrices place)
    (harrisRealSplitGenerator_complex D C)
  simpa only [D.complexLieChartEquiv_tmul C, one_smul, HarrisLieAlgebra.matrices_mk,
    CentralSimpleUnitaryData.harrisActualWittLie, LieHom.comp_apply, LieEquiv.coe_toLieHom,
    LieEquiv.apply_symm_apply, harrisWittLie_matrices, Pi.single_eq_same] using h

private theorem harrisRealPositive_multiplier {Y : D.realLieAlgebra}
    (hY : HarrisRealPositiveDirection D C Y) : ν Y = 0 := by
  obtain ⟨k, hk, h⟩ := hY
  have h' := congrArg ν h
  rw [lieMultiplier_lie, map_smul, smul_eq_mul] at h'
  exact (mul_eq_zero.mp h'.symm).resolve_left hk.ne'

/-- The distinguished block of a real positive direction has strictly positive
Witt weights. -/
theorem harrisRealPositive_mem_wittPositive {Y : D.realLieAlgebra}
    (hY : HarrisRealPositiveDirection D C Y) :
    (wittConjugation hab).symm (e (Y : B) place) ∈ positive a b := by
  obtain ⟨k, hk, h⟩ := hY
  let w := wittConjugation hab
  let Z := w.symm (e (Y : B) place)
  have heig : ⁅splitElement a b, Z⁆ = (k : ℂ) • Z := by
    apply w.injective
    have he := congrArg (fun T : D.realLieAlgebra => e (T : B) place) h
    change e ((X : B) * Y - (Y : B) * X) place = e (k • (Y : B)) place at he
    rw [map_sub, _root_.map_mul, _root_.map_mul, map_smul, Pi.sub_apply, Pi.mul_apply, Pi.mul_apply,
      Pi.smul_apply, harrisRealSplitMatrix D C] at he
    rw [Ring.lie_def, map_sub, _root_.map_mul, _root_.map_mul, map_smul,
      show w Z = e (Y : B) place from w.apply_symm_apply _]
    exact he
  apply mem_positive.mpr
  intro i j hij
  have hentry := congrArg (fun T : Mat => T i j) heig
  change ⁅splitElement a b, Z⁆ i j = ((k : ℂ) • Z) i j at hentry
  rw [lie_splitElement_apply, Matrix.smul_apply, smul_eq_mul] at hentry
  have hscalar : ((weight a b i - weight a b j : ℤ) : ℂ) - (k : ℂ) ≠ 0 := by
    intro hzero
    have hre := congrArg Complex.re (sub_eq_zero.mp hzero)
    simp only [Int.cast_sub, Complex.sub_re, Complex.intCast_re, Complex.ofReal_re] at hre
    have hle : (weight a b i : ℝ) ≤ (weight a b j : ℝ) := by exact_mod_cast hij
    linarith
  change Z i j = 0
  exact (mul_eq_zero.mp (by rw [sub_mul, hentry, sub_self])).resolve_left hscalar

private theorem wittBasis_firstColumn :
    wittBasis hab (Pi.single a (1 : ℂ)) = col := by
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

private theorem harrisRealPositive_mulVec_eq_zero {Y : D.realLieAlgebra}
    (hY : HarrisRealPositiveDirection D C Y) : e (Y : B) place *ᵥ col = 0 := by
  let Z := (wittConjugation hab).symm (e (Y : B) place)
  have hz : Z *ᵥ Pi.single a 1 = 0 := by
    funext i
    rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply]
    exact mem_positive.mp (harrisRealPositive_mem_wittPositive D C hY) i a
      (by rw [weight_left]; exact weight_le_one a b i)
  rw [← wittBasis_firstColumn (r := r), ← (wittConjugation hab).apply_symm_apply (e (Y : B) place)]
  change Matrix.toLinAlgEquiv' (Matrix.toLinAlgEquiv'.symm
    ((wittBasis hab).conjAlgEquiv ℂ (Matrix.toLinAlgEquiv' Z)))
      (wittBasis hab (Pi.single a 1)) = 0
  simp only [AlgEquiv.apply_symm_apply, LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, Matrix.toLinAlgEquiv'_apply, hz, map_zero]

private theorem matrixExp_mulVec_eq_self {U : Mat} (hU : U *ᵥ col = 0) :
    NormedSpace.exp U *ᵥ col = col := by
  let T := Matrix.vecMulVec col (Pi.single a (1 : ℂ))
  have h : SemiconjBy T (0 : Mat) U := by
    change T * 0 = U * T
    rw [mul_zero, Matrix.mul_vecMulVec, hU]
    ext i j
    simp [Matrix.vecMulVec_apply]
  have hexp : NormedSpace.exp U * T = T := by
    simpa only [SemiconjBy, NormedSpace.exp_zero, mul_one] using h.exp_right.symm
  funext i
  have hi := congrArg (fun M : Mat => M i a) hexp
  rw [Matrix.mul_vecMulVec] at hi
  simpa only [T, Matrix.vecMulVec_apply, Pi.single_eq_same, mul_one] using hi

private theorem harrisRealPositiveExp_mulVec {Y : D.realLieAlgebra}
    (hY : HarrisRealPositiveDirection D C Y) (t : ℝ) :
    (harrisMatrixAt place (chart (D.pointsExp C (t • Y))) : Mat) *ᵥ col = col := by
  change e (D.realExp C (t • (Y : B))) place *ᵥ col = col
  rw [D.realMatrixEquiv_realExp C, map_smul, Pi.exp_def]
  change NormedSpace.exp (t • (e (Y : B)) place) *ᵥ col = col
  apply matrixExp_mulVec_eq_self
  rw [Matrix.smul_mulVec, harrisRealPositive_mulVec_eq_zero D C hY, smul_zero]

/-- Exponentiate a real positive direction as a point of the line stabilizer. -/
def harrisRealPositivePoint {Y : D.realLieAlgebra} (hY : HarrisRealPositiveDirection D C Y)
    (t : ℝ) : P := by
  refine ⟨D.pointsExp C (t • Y), ?_⟩
  change chart (D.pointsExp C (t • Y)) ∈ harrisIsotropicLineStabilizer hr
  apply (mem_harrisIsotropicLineStabilizer_iff hr _).mpr
  refine ⟨1, ?_⟩
  simpa only [Units.val_one, one_smul] using harrisRealPositiveExp_mulVec D C hY t

/-- Positive eigenvectors exponentiate to multiplier-one stabilizer points
with trivial relative twist. -/
def HarrisPositiveExponentialStatement : Prop :=
  ∀ (Y : D.realLieAlgebra) (hY : HarrisRealPositiveDirection D C Y) (t : ℝ),
    Points.multiplier σ ℝ (D.pointsExp C (t • Y)) = 1 ∧
      (∀ s : ℂ, harrisRealRankOneTwist D C hr s (harrisRealPositivePoint D C hY t) = 1)

theorem harrisPositiveExponential : HarrisPositiveExponentialStatement D C := by
  intro Y hY t
  have hmult : Points.multiplier σ ℝ (D.pointsExp C (t • Y)) = 1 := by
    apply Units.ext
    change Real.exp (ν (t • Y)) = 1
    rw [map_smul, harrisRealPositive_multiplier D C hY, smul_zero, Real.exp_zero]
  refine ⟨hmult, fun s => ?_⟩
  let p := harrisRealPositivePoint D C hY t
  let p' : harrisIsotropicLineStabilizer (d := place) hr := ⟨chart (p : G), p.property⟩
  have hline := (harrisIsotropicLineCharacter_smul hr p').symm.trans
    (harrisRealPositiveExp_mulVec D C hY t)
  have hchar : (harrisIsotropicLineCharacter hr p' : ℂ) = 1 := by
    simpa only [Pi.smul_apply, smul_eq_mul, harrisIsotropicColumn_last, mul_one] using
      congrFun hline b
  have hmult' : (harrisArchimedeanInvolution (r + 2) (E →+* ℝ) place).multiplier (p' : _) = 1 :=
    (C.realSimilitudesEquiv_multiplier D.totallyRealBasis _).trans hmult
  apply Units.ext
  change Complex.exp (s * (harrisIsotropicLineLogModulus hr p' : ℂ)) = 1
  rw [harrisIsotropicLineLogModulus, hchar, hmult']
  simp

end Langlands.Shimura.KottwitzReal
