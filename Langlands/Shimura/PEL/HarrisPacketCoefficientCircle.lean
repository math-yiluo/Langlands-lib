import Langlands.Shimura.PEL.HarrisPacketSummandUnitaryCohomology
import Langlands.Shimura.Coefficients.SimilitudeExponentialJet
import Langlands.Shimura.Unitary.HarrisUnitaryDiagonalCircle
import Langlands.Representation.Archimedean.LinearActionAndDual
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! # The diagonal circle on the Harris algebraic coefficients -/

noncomputable section

open scoped Classical TensorProduct Matrix.Norms.Operator
open Algebra NumberField Langlands.Archimedean Module

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "Places" => E →+* ℝ
local notation "place₀" => C.distinguished
local notation "ι" => harrisPacketUnitaryPairInclusion D C
local notation "φ" => D.complexLieChartEquiv C
local notation "κ" => D.archimedeanCentralizerChartEquiv C
local notation "σ" => D.rationalInvolution
local notation "M" => Places → Matrix (Fin n) (Fin n) ℂ
local notation "B" => ℝ ⊗[ℚ] A
local notation "𝔲" => HarrisUnitaryLieAlgebra n Places
local notation "K" => harrisUnitaryCompact n Places place₀
local notation "Q" => harrisUnitaryStabilizerPair n Places place₀
local notation "chart" => C.realSimilitudesEquiv D.totallyRealBasis

local instance harrisPacketCoefficientCirclePlacesFintype : Fintype Places := Fintype.ofFinite Places

/-- The diagonal Lie element obtained from the exponents of the coefficient circle. -/
def harrisPacketCoefficientCircleGrading (c : Places → Fin n → ℤ) : 𝔲 :=
  HarrisUnitaryLieAlgebra.mk (Kostant.productDiagonalGrading (fun i j => (c i j : ℝ)))

private theorem diagonalCircle_pointsExp (c : Places → Fin n → ℤ) :
    ∃ X : D.realLieAlgebra,
      (ι).lieHom (Complex.I • harrisPacketCoefficientCircleGrading c) = (1 : ℂ) ⊗ₜ[ℝ] X ∧
      ∀ t : ℝ, ((ι).groupHom (harrisUnitaryCompactDiagonalCircle place₀ c (Circle.exp t))).val =
        D.pointsExp C (t • X) := by
  let γ (t : ℝ) : K := harrisUnitaryCompactDiagonalCircle place₀ c (Circle.exp t)
  let Y : 𝔲 := Complex.I • harrisPacketCoefficientCircleGrading c
  have hγ : (Q).IsTangent γ Y := isHarrisUnitaryTangent_diagonalCircle place₀ c
  have hc := harrisUnitaryStabilizerPair_isCompatible (n := n) (I := Places) (d := place₀)
    (Nat.zero_lt_of_lt C.rank_gt_one)
  have hY := hc.tangent_mem_realForm γ Y hγ
  change Y.matrices + harrisArchimedeanInvolution n Places place₀ Y.matrices = 0 at hY
  let Z := harrisUnitaryLieInclusion n Places Y
  have hZ : Z ∈ harrisRealForm n Places place₀ := by
    change (0 : ℂ).im = 0 ∧ Y.matrices + harrisArchimedeanInvolution n Places place₀ Y.matrices =
      algebraMap ℝ M (0 : ℂ).re
    simp only [Complex.zero_im, true_and, Complex.zero_re, map_zero, hY]
  rw [← D.complexLieChartEquiv_image_realForm C] at hZ
  obtain ⟨_, ⟨X, rfl⟩, hX⟩ := hZ
  refine ⟨X, (φ).symm_apply_eq.mpr hX.symm, ?_⟩
  rw [D.complexLieChartEquiv_tmul C, one_smul] at hX
  have hXm : D.realMatrixEquiv C X = Y.matrices := congrArg HarrisLieAlgebra.matrices hX
  have hν : ((σ).baseChange ℝ).lieMultiplier D.injective_algebraMap_real X = 0 :=
    Complex.ofReal_injective (congrArg HarrisLieAlgebra.factor hX)
  intro t
  apply (chart).injective
  have hg := congrArg Subtype.val
    ((κ).apply_symm_apply ((harrisUnitaryPairInclusion n Places place₀).groupHom (γ t)))
  change chart (((ι).groupHom (γ t)).val) =
    (harrisArchimedeanInvolution n Places place₀).unitaryInclusion (γ t).val at hg
  rw [hg]
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change ((γ t).val.val : M) = D.realMatrixEquiv C (D.realExp C (t • (X : B)))
    rw [D.realMatrixEquiv_realExp C, map_smul, hXm]
    erw [@Pi.exp_def Places (fun _ => Matrix (Fin n) (Fin n) ℂ) _ _ _ _ (t • Y.matrices)]
    funext i
    change ((γ t).val.val : M) i =
      NormedSpace.exp (t • (Complex.I • Matrix.diagonal (fun j => (((c i j : ℝ)) : ℂ))))
    rw [harrisUnitaryCompactDiagonalCircle_apply_matrix, ← Matrix.diagonal_smul,
      ← Matrix.diagonal_smul, Matrix.exp_diagonal]
    apply congrArg Matrix.diagonal
    funext j
    rw [← Circle.exp_intCast_mul, Circle.coe_exp, Complex.exp_eq_exp_ℂ,
      Complex.ofReal_mul, Complex.ofReal_intCast]
    erw [@Pi.coe_exp (Fin n) (fun _ => ℂ) _ _ _ _
      (t • Complex.I • (fun j => (((c i j : ℝ)) : ℂ))) j]
    congr 1
    change (c i j : ℂ) * t * Complex.I = (t : ℂ) * (Complex.I * (c i j : ℂ))
    ring
  · have hs : ((σ).baseChange ℝ).lieMultiplier D.injective_algebraMap_real (t • X) =
        AlgebraInvolution.lieScalar (t • X).2 :=
      ((σ).baseChange ℝ).lieMultiplier_eq D.injective_algebraMap_real (t • X)
        (AlgebraInvolution.add_apply_eq_lieScalar (t • X).2)
    rw [map_smul, hν, smul_zero] at hs
    apply Units.ext
    change 1 = Real.exp (AlgebraInvolution.lieScalar (t • X).2)
    rw [← hs, Real.exp_zero]

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]

local notation "ξ" => ℂ ⊗[L] W

/-- The actual algebraic coefficient representation on the diagonal circle
of the multiplier-one compact subgroup. -/
def harrisPacketCoefficientCircle (coeff : ((σ).baseChange L).AlgebraicRepresentation W)
    (c : Places → Fin n → ℤ) : Representation ℂ Circle ξ := by
  let r : D.archimedeanCentralizer C →* Module.End ℂ ξ := D.coefficientKRepresentation C coeff
  let j : Circle →* D.archimedeanCentralizer C :=
    MonoidHom.comp (ι).groupHom (harrisUnitaryCompactDiagonalCircle place₀ c)
  exact MonoidHom.comp r j

/-- The normalized circle differential of the algebraic coefficients is the
coefficient Lie action on the product diagonal grading. -/
theorem hasCircleDifferential_harrisPacketCoefficientCircle
    (coeff : ((σ).baseChange L).AlgebraicRepresentation W) (c : Places → Fin n → ℤ) :
    HasCircleDifferential (V := ξ) (harrisPacketCoefficientCircle D C coeff c)
      (D.coefficientLie coeff ((ι).lieHom (harrisPacketCoefficientCircleGrading c))) := by
  let : Module.Finite ℚ A := D.finite_rat
  intro v ℓ
  obtain ⟨X, hX, hcurve⟩ := diagonalCircle_pointsExp D C c
  have h := D.hasDerivAt_pair_coefficientRepresentation_pointsExp C coeff X ℓ v
  rw [← hX, map_smul, map_smul, LinearMap.smul_apply] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  change ℓ (D.coefficientRepresentation coeff
    (((ι).groupHom (harrisUnitaryCompactDiagonalCircle place₀ c (Circle.exp t))).val) v) =
    ℓ (D.coefficientRepresentation coeff (D.pointsExp C (t • X)) v)
  rw [hcurve]

/-- The differential on the contragredient circle action is the negative
transpose of the coefficient differential. -/
theorem hasCircleDifferential_harrisPacketCoefficientCircle_dual [FiniteDimensional L W]
    (coeff : ((σ).baseChange L).AlgebraicRepresentation W) (c : Places → Fin n → ℤ) :
    HasCircleDifferential (V := Module.Dual ℂ ξ)
      (Representation.dual (k := ℂ) (G := Circle) (V := ξ) (harrisPacketCoefficientCircle D C coeff c))
      (contragredientLie (D.coefficientLie coeff) ((ι).lieHom (harrisPacketCoefficientCircleGrading c))) := by
  intro ℓ ev
  obtain ⟨v, rfl⟩ := (Module.evalEquiv ℂ ξ).surjective ev
  let θ := harrisPacketCoefficientCircle D C coeff c
  let H := D.coefficientLie coeff ((ι).lieHom (harrisPacketCoefficientCircleGrading c))
  have h := hasCircleDifferential_harrisPacketCoefficientCircle D C coeff c v ℓ
  let f (t : ℝ) := ℓ (θ (Circle.exp t) v)
  change HasDerivAt f (ℓ (Complex.I • H v)) 0 at h
  have hf : HasDerivAt f (ℓ (Complex.I • H v)) (-(0 : ℝ)) := by rwa [neg_zero]
  have hd := hf.scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).neg)
  change HasDerivAt (fun t => ℓ (θ ((Circle.exp t)⁻¹) v)) ((Complex.I • (-H.dualMap ℓ)) v) 0
  simp only [f, Function.comp_def, Circle.exp_neg, neg_one_smul, map_smul, smul_eq_mul] at hd
  convert hd using 1
  simp [LinearMap.dualMap_apply, smul_eq_mul]

end Langlands.Shimura.KottwitzReal
