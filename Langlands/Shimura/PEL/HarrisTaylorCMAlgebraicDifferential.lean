import Langlands.Shimura.Coefficients.ComplexCoefficientCurveJets
import Langlands.Shimura.PEL.HarrisTaylorCMBettiCohomology
import Langlands.Shimura.Unitary.HarrisComplexLieSplitting
import Langlands.Shimura.Unitary.HarrisTangentCurves
import Langlands.Shimura.Unitary.RationalScalarExtension
import Langlands.Shimura.Unitary.SimilitudeCoefficientModule

/-! # The real and algebraic Harris coefficient differentials -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField AlgebraInvolution _root_.Algebra NormedSpace
open scoped TensorProduct Matrix Matrix.Norms.Operator Classical

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem matrix_curves_ext {n : ℕ} {a b : Matrix (Fin n) (Fin n) ComplexCoefficientCurve}
    (h : ∀ t, a.map (ComplexCoefficientCurve.eval t) = b.map (ComplexCoefficientCurve.eval t)) :
    a = b := by
  ext i j t
  exact congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) (h t)

private theorem hasDerivAt_exp_entry {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => exp (t • X) i j) (X i j) 0 := by
  have he := hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  rw [zero_smul, exp_zero, one_mul] at he
  let L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
  exact L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) he

private def expMatrixCurve {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ComplexCoefficientCurve :=
  fun i j => ⟨_, (hasDerivAt_exp_entry X i j).differentiableAt⟩

@[simp] private theorem expMatrixCurve_eval {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    (expMatrixCurve X).map (ComplexCoefficientCurve.eval t) = exp (t • X) := rfl

private def expMatrixCurveUnit {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix (Fin n) (Fin n) ComplexCoefficientCurve)ˣ where
  val := expMatrixCurve X
  inv := expMatrixCurve (-X)
  val_inv := by
    apply matrix_curves_ext
    intro t
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero (ComplexCoefficientCurve.eval t))
      (map_one (ComplexCoefficientCurve.eval t)), expMatrixCurve_eval, expMatrixCurve_eval, smul_neg]
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (t • X)).neg_right, add_neg_cancel, exp_zero]
  inv_val := by
    apply matrix_curves_ext
    intro t
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero (ComplexCoefficientCurve.eval t))
      (map_one (ComplexCoefficientCurve.eval t)), expMatrixCurve_eval, expMatrixCurve_eval, smul_neg]
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (t • X)).neg_left, neg_add_cancel, exp_zero]

@[simp] private theorem expMatrixCurve_jet {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    (expMatrixCurve X).map ComplexCoefficientCurve.jet =
      1 + (DualRing.eps : DualRing ℂ) • X.map (algebraMap ℂ (DualRing ℂ)) := by
  ext i j
  have hd := (hasDerivAt_exp_entry X i j).deriv
  have h₀ : exp ((0 : ℝ) • X) = 1 := by rw [zero_smul, exp_zero]
  rw [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply]
  apply DualRing.ext
  · simp only [ComplexCoefficientCurve.fst_jet, DualRing.fst_add]
    change exp ((0 : ℝ) • X) i j = _
    rw [h₀]
    simp [Matrix.one_apply]
  · simp only [ComplexCoefficientCurve.snd_jet, DualRing.snd_add]
    change deriv (fun t : ℝ => exp (t • X) i j) 0 = _
    rw [hd]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]

private theorem hasDerivAt_exp_real (c : ℝ) :
    HasDerivAt (fun t : ℝ => (Real.exp (t * c) : ℂ)) ↑c 0 := by
  simpa using (((hasDerivAt_id (0 : ℝ)).mul_const c).exp).ofReal_comp

private def expScalarCurve (c : ℝ) : ComplexCoefficientCurve :=
  ⟨_, (hasDerivAt_exp_real c).differentiableAt⟩

private def expScalarCurveUnit (c : ℝ) : ComplexCoefficientCurveˣ where
  val := expScalarCurve c
  inv := expScalarCurve (-c)
  val_inv := Subtype.ext (funext fun t => by
    change (↑(Real.exp (t * c)) : ℂ) * ↑(Real.exp (t * -c)) = 1
    rw [← Complex.ofReal_mul, ← Real.exp_add, mul_neg, add_neg_cancel, Real.exp_zero, Complex.ofReal_one])
  inv_val := Subtype.ext (funext fun t => by
    change (↑(Real.exp (t * -c)) : ℂ) * ↑(Real.exp (t * c)) = 1
    rw [← Complex.ofReal_mul, ← Real.exp_add, mul_neg, neg_add_cancel, Real.exp_zero, Complex.ofReal_one])

private theorem expScalarCurve_jet (c : ℝ) :
    ComplexCoefficientCurve.jet (expScalarCurve c) = 1 + (c : ℂ) • DualRing.eps := by
  apply DualRing.ext
  · rw [ComplexCoefficientCurve.fst_jet, DualRing.fst_add, DualRing.fst_one,
      DualRing.fst_smul, DualRing.fst_eps, mul_zero, add_zero]
    change (↑(Real.exp (0 * c)) : ℂ) = 1
    rw [zero_mul, Real.exp_zero, Complex.ofReal_one]
  · rw [ComplexCoefficientCurve.snd_jet, DualRing.snd_add, DualRing.snd_one,
      DualRing.snd_smul, DualRing.snd_eps, mul_one, zero_add]
    exact (hasDerivAt_exp_real c).deriv

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F] {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {W : Type} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "Places" => (E →+* ℝ)
local notation "B" => (ℂ ⊗[ℚ] A)
local notation "G" => D.rationalInvolution
local notation "place" => C.distinguished
local notation "𝔤" => AlgebraInvolution.similitudeLieAlgebra (AlgebraInvolution.baseChange G ℂ)
local notation "basisE" => D.totallyRealBasis

omit [NumberField E] [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ E A]
  [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
include D in
private theorem injective_harrisAlgebraMap : Function.Injective (algebraMap ℂ B) := by
  have : IsSimpleRing A := D.simple
  exact Algebra.TensorProduct.includeLeft_injective (S := ℂ) (algebraMap ℚ A).injective

private def expCurvePoint (x : HarrisLieAlgebra n Places) : (G).Points ComplexCoefficientCurve :=
  (C.scalarGroupSplitting basisE ComplexCoefficientCurve).symm
    (fun j => expMatrixCurveUnit (x.matrices j), expScalarCurveUnit x.factor.re)

omit [IsCMField F] [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
private theorem expCurvePoint_eval (x : HarrisLieAlgebra n Places)
    (hx : x ∈ harrisRealForm n Places place) (t : ℝ) :
    (G).pointsMap ((ComplexCoefficientCurve.eval t).restrictScalars ℚ) (expCurvePoint D C x) =
      (G).pointsMap (Complex.ofRealAm.restrictScalars ℚ)
        ((C.realSimilitudesEquiv basisE).symm (harrisExpCurve x hx t)) := by
  apply (C.scalarGroupSplitting basisE ℂ).injective
  refine (C.scalarGroupSplitting_natural basisE (ComplexCoefficientCurve.eval t) (expCurvePoint D C x)).trans ?_
  rw [C.scalarGroupSplitting_realPoint basisE]
  unfold expCurvePoint
  rw [MulEquiv.apply_symm_apply]
  apply Prod.ext
  · funext j
    apply Units.ext
    exact expMatrixCurve_eval (x.matrices j) t
  · apply Units.ext
    rfl

omit [IsCMField F] [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
private theorem expCurvePoint_jet (X : 𝔤)
    (hx : (C.harrisComplexLieEquiv basisE (injective_harrisAlgebraMap D) X) ∈ harrisRealForm n Places place) :
    let x := C.harrisComplexLieEquiv basisE (injective_harrisAlgebraMap D) X
    (G).pointsMap (ComplexCoefficientCurve.jet.restrictScalars ℚ) (expCurvePoint D C x) =
      (G).tangentPoint X.val (((G).baseChange ℂ).lieMultiplier (injective_harrisAlgebraMap D) X)
        (((G).baseChange ℂ).add_apply_eq_lieMultiplier (injective_harrisAlgebraMap D) X) := by
  intro x
  apply (C.scalarGroupSplitting basisE (DualRing ℂ)).injective
  refine (C.scalarGroupSplitting_natural basisE ComplexCoefficientCurve.jet (expCurvePoint D C x)).trans ?_
  unfold expCurvePoint
  rw [MulEquiv.apply_symm_apply]
  apply Prod.ext
  · funext j
    apply Units.ext
    exact (expMatrixCurve_jet (x.matrices j)).trans
      (C.scalarGroupSplitting_tangentPoint_matrix basisE X.val _
        (((G).baseChange ℂ).add_apply_eq_lieMultiplier (injective_harrisAlgebraMap D) X) j).symm
  · apply Units.ext
    refine Eq.trans (expScalarCurve_jet x.factor.re) ?_
    have he : (x.factor.re : ℂ) = x.factor := by
      apply Complex.ext
      · rfl
      · exact hx.1.symm
    exact (congrArg (fun c : ℂ => 1 + c • DualRing.eps) he).trans
      (C.scalarGroupSplitting_tangentPoint_multiplier basisE X.val _
        (((G).baseChange ℂ).add_apply_eq_lieMultiplier (injective_harrisAlgebraMap D) X)).symm

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
private theorem towerPoints_tangentPoint (X : 𝔤) (c : ℂ)
    (hX : X.val + (G).baseChange ℂ X.val = algebraMap ℂ B c) :
    let Y := towerLie (G) K ℂ X
    let hY : (Y.val : ℂ ⊗[K] (K ⊗[ℚ] A)) + ((G).baseChange K).baseChange ℂ Y.val =
        algebraMap ℂ (ℂ ⊗[K] (K ⊗[ℚ] A)) c := by
      change towerMap K ℂ X.val + ((G).baseChange K).baseChange ℂ (towerMap K ℂ X.val) = _
      rw [← towerMap_involution, ← map_add, hX, towerMap_scalar]
    (G).towerPoints K (DualRing ℂ) ((G).tangentPoint X.val c hX) =
      ((G).baseChange K).tangentPoint Y.val c hY := by
  intro Y hY
  have hn := baseChangeTowerEquiv_naturality (R := ℚ) (A := A)
    (DualRing.inl (R := K) (S := ℂ)) X.val
  have h₁ := DFunLike.congr_fun (baseChangeTowerEquiv_toAlgHom_eq_towerMap (A := A) K (DualRing ℂ))
    (dualInclusion (R := ℚ) X.val)
  have h₂ := DFunLike.congr_fun (baseChangeTowerEquiv_toAlgHom_eq_towerMap (A := A) K ℂ) X.val
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change towerMap K (DualRing ℂ) (1 + (DualRing.eps : DualRing ℂ) • dualInclusion X.val) =
      1 + (DualRing.eps : DualRing ℂ) • dualInclusion (towerMap K ℂ X.val)
    rw [_root_.map_add, _root_.map_one, map_smul]
    exact congrArg (fun z => 1 + (DualRing.eps : DualRing ℂ) • z)
      (h₁.symm.trans (hn.trans (congrArg (dualInclusion (R := K)) h₂)))
  · apply Units.ext
    rfl

/-- The algebraic coefficient differential, written on the Harris matrix Lie algebra. -/
def cmHarrisAlgebraicDifferential :
    HarrisLieAlgebra n Places →ₗ⁅ℂ⁆ Module.End ℂ (ℂ ⊗[K] W) :=
  (ρ.differential ℂ (D.injective_algebraMap_complex K)).comp
    ((towerLie (G) K ℂ).comp (C.harrisComplexLieEquiv basisE (injective_harrisAlgebraMap D)).symm.toLieHom)

omit [IsCMField F] [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
private theorem algebraicDifferential_on_realForm
    (σ : HarrisLieAlgebra n Places →ₗ⁅ℂ⁆ Module.End ℂ (ℂ ⊗[K] W))
    (hσ : IsHarrisDifferential (cmHarrisRealCoefficientRep D C ρ) σ)
    (x : HarrisLieAlgebra n Places) (hx : x ∈ harrisRealForm n Places place) :
    σ x = cmHarrisAlgebraicDifferential D C ρ x := by
  let e := C.harrisComplexLieEquiv basisE (injective_harrisAlgebraMap D)
  let X := e.symm x
  have he : e X = x := e.apply_symm_apply x
  let g := (G).towerPoints K ComplexCoefficientCurve (expCurvePoint D C x)
  have heval (t : ℝ) : ((G).baseChange K).pointsMap ((ComplexCoefficientCurve.eval t).restrictScalars K) g =
      cmHarrisRealCoefficientMap D C (harrisExpCurve x hx t) := by
    change ((G).baseChange K).pointsMap _ ((G).towerPoints K ComplexCoefficientCurve _) = _
    rw [← towerPoints_naturality]
    change (G).towerPoints K ℂ
      ((G).pointsMap ((ComplexCoefficientCurve.eval t).restrictScalars ℚ) (expCurvePoint D C x)) = _
    rw [expCurvePoint_eval D C x hx]
    exact (DFunLike.congr_fun (baseChangeTowerSimilitudes_toMonoidHom_eq_towerPoints K ℂ (G)) _).symm
  have hjet : ((G).baseChange K).pointsMap (ComplexCoefficientCurve.jet.restrictScalars K) g =
      ((G).baseChange K).tangentPoint (towerLie (G) K ℂ X).val
        (((G).baseChange K).baseChange ℂ |>.lieMultiplier (D.injective_algebraMap_complex K)
          (towerLie (G) K ℂ X))
        ((((G).baseChange K).baseChange ℂ).add_apply_eq_lieMultiplier (D.injective_algebraMap_complex K)
          (towerLie (G) K ℂ X)) := by
    change ((G).baseChange K).pointsMap _ ((G).towerPoints K ComplexCoefficientCurve (expCurvePoint D C x)) = _
    rw [← towerPoints_naturality]
    change (G).towerPoints K (DualRing ℂ)
      ((G).pointsMap (ComplexCoefficientCurve.jet.restrictScalars ℚ) (expCurvePoint D C x)) = _
    conv_lhs => rw [← he]
    have hj := expCurvePoint_jet D C X (he.symm ▸ hx)
    rw [hj, towerPoints_tangentPoint]
    apply Subtype.ext
    apply Prod.ext
    · apply Units.ext
      rfl
    · apply Units.ext
      have hy : (towerLie (G) K ℂ X).val +
          ((G).baseChange K).baseChange ℂ (towerLie (G) K ℂ X).val =
          algebraMap ℂ (ℂ ⊗[K] (K ⊗[ℚ] A)) (e X).factor := by
        change towerMap K ℂ X.val + ((G).baseChange K).baseChange ℂ (towerMap K ℂ X.val) = _
        rw [← towerMap_involution, ← map_add]
        exact (congrArg (towerMap K ℂ)
          (((G).baseChange ℂ).add_apply_eq_lieMultiplier (injective_harrisAlgebraMap D) X)).trans
            (towerMap_scalar K ℂ _)
      exact congrArg (fun c : ℂ => 1 + c • DualRing.eps)
        ((((G).baseChange K).baseChange ℂ).lieMultiplier_eq (D.injective_algebraMap_complex K) _ hy).symm
  apply LinearMap.ext
  intro w
  by_contra h
  have hw : σ x w - cmHarrisAlgebraicDifferential D C ρ x w ≠ 0 := sub_ne_zero.mpr h
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero ℂ hw
  have hreal := hσ (harrisExpCurve x hx) x (isHarrisTangent_harrisExpCurve x hx) w ℓ
  have halg := ComplexCoefficientCurve.hasDerivAt_act_pointsMap ρ g w ℓ
  rw [hjet, ρ.act_tangentPoint_differential, map_add, dualSnd_dualIncl, dualSnd_dualEps, zero_add] at halg
  simp_rw [heval] at halg
  have hl : ℓ (σ x w) = ℓ (cmHarrisAlgebraicDifferential D C ρ x w) := hreal.unique halg
  exact hℓ (by rw [map_sub, hl, sub_self])

omit [IsCMField F] [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
/-- An action satisfying the real tangent condition agrees with the dual-number coefficient
   action in the actual complex chart. -/
theorem eq_cmHarrisAlgebraicDifferential
    (σ : HarrisLieAlgebra n Places →ₗ⁅ℂ⁆ Module.End ℂ (ℂ ⊗[K] W))
    (hσ : IsHarrisDifferential (cmHarrisRealCoefficientRep D C ρ) σ) :
    σ = cmHarrisAlgebraicDifferential D C ρ := by
  apply LieHom.ext
  intro x
  let U := LinearMap.ker (σ.toLinearMap - (cmHarrisAlgebraicDifferential D C ρ).toLinearMap)
  have hu : Submodule.span ℂ (harrisRealForm n Places place) ≤ U := by
    apply Submodule.span_le.mpr
    intro y hy
    change σ y - cmHarrisAlgebraicDifferential D C ρ y = 0
    exact sub_eq_zero.mpr (algebraicDifferential_on_realForm D C ρ σ hσ y hy)
  have hs : Submodule.span ℂ (harrisRealForm n Places place) = ⊤ := harrisRealForm_span
  have hx : x ∈ U := hu (hs ▸ Submodule.mem_top)
  exact sub_eq_zero.mp hx

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
