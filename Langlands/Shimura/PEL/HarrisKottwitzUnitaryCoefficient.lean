import Langlands.Shimura.Coefficients.HarrisCoefficientLieStability
import Langlands.Shimura.Coefficients.ComplexCoefficientCurveJets
import Langlands.Shimura.PEL.HarrisCoefficientCentralAction
import Langlands.Shimura.PEL.HarrisKottwitzNormOneGK
import Langlands.Shimura.Unitary.ComplexGroupNaturality
import Langlands.Algebra.CentralLieProjection
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # The norm-one Harris coefficient differential -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution NumberField _root_.Algebra
open scoped Classical TensorProduct Matrix.Norms.Operator
attribute [local instance 100] LieRing.ofAssociativeRing

section Curves

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "T" => ComplexCoefficientCurve

private theorem matrixCurve_eval_ext {A B : Matrix (Fin n) (Fin n) T}
    (h : ∀ t, A.map (ComplexCoefficientCurve.eval t) = B.map (ComplexCoefficientCurve.eval t)) :
    A = B := by
  ext i j t
  exact congrArg (fun m : Matrix (Fin n) (Fin n) ℂ => m i j) (h t)

private theorem matrixCurve_deriv {f : ℝ → M} {X : M}
    (h : ∀ i j, HasDerivAt (fun t => f t i j) (X i j) 0) : HasDerivAt f X 0 := by
  let k : (Fin n → Fin n → ℂ) →L[ℝ] M :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have hf : HasDerivAt (fun t i j => f t i j) (fun i j => X i j) 0 :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (h i)
  exact k.hasFDerivAt.comp_hasDerivAt 0 hf

private theorem matrixCurve_inverse_entry {g : ℝ → Mˣ} {X : M} (h₀ : g 0 = 1)
    (h : ∀ i j, HasDerivAt (fun t => (g t : M) i j) (X i j) 0) (i j : Fin n) :
    HasDerivAt (fun t => ((g t)⁻¹ : Mˣ).val i j) (-X i j) 0 := by
  let : CompleteSpace M := inferInstanceAs (CompleteSpace (Fin n → Fin n → ℂ))
  have hh := (hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : Mˣ)).comp_hasDerivAt_of_eq 0
    (matrixCurve_deriv h) (congrArg Units.val h₀.symm)
  simp only [Function.comp_def, Ring.inverse_unit, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, inv_one, Units.val_one, one_mul, mul_one] at hh
  have hi : HasDerivAt (fun t => ((g t)⁻¹ : Mˣ).val) (-X) 0 := by
    exact hh
  let e : M →L[ℝ] ℂ := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
  exact e.hasFDerivAt.comp_hasDerivAt 0 hi

private def matrixUnitCurve {g : ℝ → Mˣ} {X : M} (h₀ : g 0 = 1)
    (h : ∀ i j, HasDerivAt (fun t => (g t : M) i j) (X i j) 0) :
    (Matrix (Fin n) (Fin n) T)ˣ where
  val := Matrix.of fun i j => ⟨_, (h i j).differentiableAt⟩
  inv := Matrix.of fun i j => ⟨_, (matrixCurve_inverse_entry h₀ h i j).differentiableAt⟩
  val_inv := by
    apply matrixCurve_eval_ext
    intro t
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero (ComplexCoefficientCurve.eval t))
      (map_one (ComplexCoefficientCurve.eval t))]
    exact (g t).val_inv
  inv_val := by
    apply matrixCurve_eval_ext
    intro t
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero (ComplexCoefficientCurve.eval t))
      (map_one (ComplexCoefficientCurve.eval t))]
    exact (g t).inv_val

private theorem matrixUnitCurve_jet {g : ℝ → Mˣ} {X : M} (h₀ : g 0 = 1)
    (h : ∀ i j, HasDerivAt (fun t => (g t : M) i j) (X i j) 0) :
    (matrixUnitCurve h₀ h).val.map ComplexCoefficientCurve.jet =
      1 + (DualRing.eps : DualRing ℂ) • X.map (algebraMap ℂ (DualRing ℂ)) := by
  ext i j
  rw [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply]
  apply DualRing.ext
  · rw [ComplexCoefficientCurve.fst_jet, DualRing.fst_add]
    change (g 0 : M) i j = _
    rw [h₀, Units.val_one]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · rw [ComplexCoefficientCurve.snd_jet, DualRing.snd_add]
    change deriv (fun t => (g t : M) i j) 0 = _
    rw [(h i j).deriv]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

end Curves

private theorem hasDerivAt_act_curve {k : Type} {A W : Type*} [Field k] [Algebra k ℂ]
    [Ring A] [Algebra k A] {σ : AlgebraInvolution k A} [AddCommGroup W] [Module k W]
    (ρ : σ.AlgebraicRepresentation W) (g : σ.Points ComplexCoefficientCurve)
    (v : ℂ ⊗[k] W) (ℓ : ℂ ⊗[k] W →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t => ℓ (ρ.act ℂ (σ.pointsMap ((ComplexCoefficientCurve.eval t).restrictScalars k) g) v))
      (ℓ (dualSnd W (ρ.act (DualRing ℂ)
        (σ.pointsMap (ComplexCoefficientCurve.jet.restrictScalars k) g) (dualIncl W v)))) 0 := by
  let p := AlgebraicCurve.coefficient ℓ (ρ.act ComplexCoefficientCurve g (AlgebraicCurve.constantVector v))
  have he (t : ℝ) : p.val t = ℓ (ρ.act ℂ
      (σ.pointsMap ((ComplexCoefficientCurve.eval t).restrictScalars k) g) v) := by
    have h := AlgebraicCurve.coefficient_act_map ρ (ComplexCoefficientCurve.eval t) g v ℓ
    simpa only [AlgebraicCurve.constantVector_self, AlgebraicCurve.coefficient_self,
      ComplexCoefficientCurve.eval_apply] using h.symm
  have h := congrArg (DualRing.snd : DualRing ℂ →ₗ[ℂ] ℂ)
    (AlgebraicCurve.coefficient_act_map ρ ComplexCoefficientCurve.jet g v ℓ)
  have hv : (AlgebraicCurve.constantVector v : DualRing ℂ ⊗[k] W) = dualIncl W v :=
    rTensor_inl_eq_dualIncl v
  rw [hv, AlgebraicCurve.snd_coefficient, ComplexCoefficientCurve.snd_jet] at h
  rw [h]
  exact p.property.hasDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (he t).symm)

universe u v w a

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "G" => D.rationalInvolution
local notation "σm" => harrisArchimedeanInvolution n I d
local notation "U" => HarrisUnitaryGroup n I d
local notation "B" => ℂ ⊗[ℚ] A
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "ξ" => ℂ ⊗[L] W
local notation "chart" => C.realSimilitudesEquiv D.totallyRealBasis
local notation "j" => (σm).unitaryInclusion
local notation "φ" => D.complexLieChartEquiv C

/-- The algebraic coefficient action restricted to the multiplier-one Harris matrix group. -/
def unitaryCoefficientRepresentation : Representation ℂ U ξ :=
  (D.coefficientRepresentation ρ).comp ((chart).symm.toMonoidHom.comp (j))

/-- The restriction of the complexified coefficient differential to the multiplier-zero Lie
algebra in Harris matrix coordinates. -/
def unitaryCoefficientLie : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ ξ :=
  (D.coefficientLie ρ).comp ((φ).symm.toLieHom.comp (harrisUnitaryLieInclusion n I))

local notation "T" => ComplexCoefficientCurve
local notation "e" => C.scalarMatrixEquiv D.totallyRealBasis ℂ

private theorem scalarMatrixEquiv_ofReal (X : ℝ ⊗[ℚ] A) (i : I) :
    e (changeCoefficients (Complex.ofRealAm.restrictScalars ℚ) X) i =
      (D.realMatrixEquiv C X i, (D.realMatrixEquiv C X i).map star) := by
  have ht : baseChangeTowerEquiv ℚ ℝ ℂ A
      (changeCoefficients (Complex.ofRealAm.restrictScalars ℚ) X) = (1 : ℂ) ⊗ₜ[ℝ] X := by
    apply (baseChangeTowerEquiv ℚ ℝ ℂ A).symm.injective
    rw [AlgEquiv.symm_apply_apply]
    induction X using TensorProduct.inductionOn with
    | tmul r a =>
      rw [changeCoefficients_tmul, baseChangeTowerEquiv_symm_tmul]
      change (r : ℂ) ⊗ₜ[ℚ] a = (r • (1 : ℂ)) ⊗ₜ[ℚ] a
      rw [Algebra.smul_def, mul_one]
      rfl
    | add X Y hX hY => simp only [map_add, TensorProduct.tmul_add, hX, hY]
  rw [HarrisSignatureCharts.scalarMatrixEquiv, AlgEquiv.trans_apply, ht,
    HarrisSignatureCharts.iteratedScalarMatrixEquiv_tmul, one_smul, one_smul]
  rfl

private def unitaryCurvePlace (γ : ℝ → U) (i : I) (t : ℝ) : Mˣ :=
  MulEquiv.piUnits (γ t).val i

omit [NumberField E] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
private theorem unitaryCurvePlace_zero {γ : ℝ → U} {X : HarrisUnitaryLieAlgebra n I}
    (h : IsHarrisUnitaryTangent γ X) (i : I) : unitaryCurvePlace D C γ i 0 = 1 := by
  unfold unitaryCurvePlace
  rw [h.1]
  rfl

omit [NumberField E] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
private theorem unitaryTangent_skew {γ : ℝ → U} {X : HarrisUnitaryLieAlgebra n I}
    (h : IsHarrisUnitaryTangent γ X) : (σm) X.matrices = -X.matrices := by
  funext i
  ext p q
  let θ := signatureAdjoint n (if i = d then n - 1 else n)
  let u := unitaryCurvePlace D C γ i
  have hu (a b : Fin n) : HasDerivAt (fun t => (u t : M) a b) (X.matrices i a b) 0 := h.2 i a b
  let ℓ : M →L[ℝ] ℂ := ((Matrix.entryLinearMap ℝ ℂ p q).comp θ.linear).toContinuousLinearMap
  have hd := ℓ.hasFDerivAt.comp_hasDerivAt 0 (matrixCurve_deriv hu)
  have he (t : ℝ) : ((u t)⁻¹ : Mˣ).val p q = ℓ (u t).val := by
    have hmul : (u t : M) * θ (u t).val = 1 :=
      congrFun (((σm).mem_unitary_iff (γ t).val).mp (γ t).property) i
    have hinv := (u t).inv_val
    change ((u t)⁻¹ : Mˣ).val * (u t : M) = 1 at hinv
    have heq : θ (u t).val = ((u t)⁻¹ : Mˣ).val := by
      calc
        θ (u t).val = (((u t)⁻¹ : Mˣ).val * (u t : M)) * θ (u t).val := by rw [hinv, one_mul]
        _ = ((u t)⁻¹ : Mˣ).val := by rw [mul_assoc, hmul, mul_one]
    exact congrArg (fun m : M => m p q) heq.symm
  exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall he)).unique
    (matrixCurve_inverse_entry (unitaryCurvePlace_zero D C h i) hu p q)

private def unitaryCurvePoint {γ : ℝ → U} {X : HarrisUnitaryLieAlgebra n I}
    (h : IsHarrisUnitaryTangent γ X) : (G).Points T :=
  (C.scalarGroupSplitting D.totallyRealBasis T).symm
    (fun i => matrixUnitCurve (unitaryCurvePlace_zero D C h i) (h.2 i), 1)

private theorem unitaryCurvePoint_eval {γ : ℝ → U} {X : HarrisUnitaryLieAlgebra n I}
    (h : IsHarrisUnitaryTangent γ X) (t : ℝ) :
    (G).pointsMap ((ComplexCoefficientCurve.eval t).restrictScalars ℚ) (unitaryCurvePoint D C h) =
      (G).pointsMap (Complex.ofRealAm.restrictScalars ℚ) ((chart).symm ((j) (γ t))) := by
  apply (C.scalarGroupSplitting D.totallyRealBasis ℂ).injective
  refine (C.scalarGroupSplitting_natural D.totallyRealBasis
    (ComplexCoefficientCurve.eval t) (unitaryCurvePoint D C h)).trans ?_
  let g := (chart).symm ((j) (γ t))
  have hg := (chart).apply_symm_apply ((j) (γ t))
  rw [unitaryCurvePoint, MulEquiv.apply_symm_apply]
  apply Prod.ext
  · funext i
    apply Units.ext
    change ((γ t).val : I → M) i =
      (e (changeCoefficients (Complex.ofRealAm.restrictScalars ℚ) (g.val.1 : ℝ ⊗[ℚ] A)) i).1
    rw [scalarMatrixEquiv_ofReal D C]
    exact (congrArg (fun z : (σm).similitudes => (z.val.1 : I → M) i) hg).symm
  · apply Units.ext
    change (ComplexCoefficientCurve.eval t) 1 = ((g.val.2 : ℝ) : ℂ)
    rw [_root_.map_one, show g.val.2 = 1 from
      congrArg (fun z : (σm).similitudes => z.val.2) hg, Units.val_one, Complex.ofReal_one]

private theorem unitaryCurvePoint_jet {γ : ℝ → U} {X : HarrisUnitaryLieAlgebra n I}
    (h : IsHarrisUnitaryTangent γ X) (Y : ℝ ⊗[ℚ] A) (hY : D.realMatrixEquiv C Y = X.matrices)
    (hZ : let Z := changeCoefficients (Complex.ofRealAm.restrictScalars ℚ) Y
      Z + (G).baseChange ℂ Z = algebraMap ℂ B 0) :
    let Z := changeCoefficients (Complex.ofRealAm.restrictScalars ℚ) Y
    (G).pointsMap (ComplexCoefficientCurve.jet.restrictScalars ℚ) (unitaryCurvePoint D C h) =
      (G).tangentPoint Z 0 hZ := by
  intro Z
  apply (C.scalarGroupSplitting D.totallyRealBasis (DualRing ℂ)).injective
  refine (C.scalarGroupSplitting_natural D.totallyRealBasis ComplexCoefficientCurve.jet
    (unitaryCurvePoint D C h)).trans ?_
  rw [unitaryCurvePoint, MulEquiv.apply_symm_apply]
  apply Prod.ext
  · funext i
    apply Units.ext
    let e' := C.scalarMatrixEquiv D.totallyRealBasis (DualRing ℂ)
    have he : e' (dualInclusion (R := ℚ) Z) =
        fun i => ((e Z i).1.map (algebraMap ℂ (DualRing ℂ)), (e Z i).2.map (algebraMap ℂ (DualRing ℂ))) :=
      C.scalarMatrixEquiv_natural D.totallyRealBasis (Algebra.ofId ℂ (DualRing ℂ)) Z
    change (matrixUnitCurve (unitaryCurvePlace_zero D C h i) (h.2 i)).val.map ComplexCoefficientCurve.jet =
      (e' (1 + (DualRing.eps : DualRing ℂ) • dualInclusion Z) i).1
    refine (matrixUnitCurve_jet (g := unitaryCurvePlace D C γ i) (X := X.matrices i)
      (unitaryCurvePlace_zero D C h i) (h.2 i)).trans ?_
    rw [map_add, _root_.map_one, map_smul, he]
    change 1 + (DualRing.eps : DualRing ℂ) • (X.matrices i).map (algebraMap ℂ (DualRing ℂ)) =
      1 + (DualRing.eps : DualRing ℂ) • (e Z i).1.map (algebraMap ℂ (DualRing ℂ))
    dsimp only [Z]
    rw [scalarMatrixEquiv_ofReal D C, hY]
  · apply Units.ext
    change ComplexCoefficientCurve.jet 1 = 1 + (0 : ℂ) • (DualRing.eps : DualRing ℂ)
    rw [_root_.map_one, zero_smul, add_zero]

omit [IsScalarTower E F A] in
private theorem towerPoints_tangentPoint (Z : B) (hZ : Z + (G).baseChange ℂ Z = algebraMap ℂ B 0)
    (hZ' : towerMap L ℂ Z + ((G).baseChange L).baseChange ℂ (towerMap L ℂ Z) =
      algebraMap ℂ (ℂ ⊗[L] (L ⊗[ℚ] A)) 0) :
    (G).towerPoints L (DualRing ℂ) ((G).tangentPoint Z 0 hZ) =
      ((G).baseChange L).tangentPoint (towerMap L ℂ Z) 0 hZ' := by
  have hn := baseChangeTowerEquiv_naturality (R := ℚ) (A := A)
    (DualRing.inl (R := L) (S := ℂ)) Z
  have h₁ := DFunLike.congr_fun (baseChangeTowerEquiv_toAlgHom_eq_towerMap (A := A) L (DualRing ℂ))
    (dualInclusion (R := ℚ) Z)
  have h₂ := DFunLike.congr_fun (baseChangeTowerEquiv_toAlgHom_eq_towerMap (A := A) L ℂ) Z
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change towerMap L (DualRing ℂ) (1 + (DualRing.eps : DualRing ℂ) • dualInclusion Z) =
      1 + (DualRing.eps : DualRing ℂ) • dualInclusion (towerMap L ℂ Z)
    rw [map_add, _root_.map_one, map_smul]
    exact congrArg (fun z => 1 + (DualRing.eps : DualRing ℂ) • z)
      (h₁.symm.trans (hn.trans (congrArg (dualInclusion (R := L)) h₂)))
  · rfl

/-- Every matrix coefficient of the norm-one group action differentiates to the restricted
coefficient Lie action along every unitary tangent curve. -/
theorem isHarrisUnitaryDifferential_unitaryCoefficientLie :
    IsHarrisUnitaryDifferential (unitaryCoefficientRepresentation D C ρ)
      (unitaryCoefficientLie D C ρ) := by
  intro γ X h v ℓ
  let y := (D.realMatrixEquiv C).symm X.matrices
  have hy : D.realMatrixEquiv C y = X.matrices := (D.realMatrixEquiv C).apply_symm_apply _
  have hsum : y + (G).baseChange ℝ y = algebraMap ℝ (ℝ ⊗[ℚ] A) 0 := by
    apply (D.realMatrixEquiv C).injective
    rw [map_add, D.realMatrixEquiv_involution C, hy, unitaryTangent_skew D C h, add_neg_cancel,
      map_zero, map_zero]
  let Y : D.realLieAlgebra := ⟨y, 0, hsum⟩
  have hν : ((G).baseChange ℝ).lieMultiplier D.injective_algebraMap_real Y = 0 :=
    ((G).baseChange ℝ).lieMultiplier_eq D.injective_algebraMap_real Y hsum
  have hX : (φ).symm (harrisUnitaryLieInclusion n I X) = (1 : ℂ) ⊗ₜ[ℝ] Y := by
    apply (φ).injective
    change (φ) ((φ).symm (harrisUnitaryLieInclusion n I X)) = (φ) ((1 : ℂ) ⊗ₜ[ℝ] Y)
    rw [LieEquiv.apply_symm_apply, D.complexLieChartEquiv_tmul C, one_smul, hν, Complex.ofReal_zero]
    change harrisUnitaryLieInclusion n I X = HarrisLieAlgebra.mk 0 (D.realMatrixEquiv C y)
    rw [hy]
    rfl
  let Z := changeCoefficients (Complex.ofRealAm.restrictScalars ℚ) y
  have hZ : Z + (G).baseChange ℂ Z = algebraMap ℂ B 0 := by
    change changeCoefficients (Complex.ofRealAm.restrictScalars ℚ) y +
      (G).baseChange ℂ (changeCoefficients (Complex.ofRealAm.restrictScalars ℚ) y) = _
    rw [← changeCoefficients_involution, ← map_add, hsum, changeCoefficients_scalar, map_zero]
  have hZ' : towerMap L ℂ Z + ((G).baseChange L).baseChange ℂ (towerMap L ℂ Z) =
      algebraMap ℂ (ℂ ⊗[L] (L ⊗[ℚ] A)) 0 := by
    rw [← towerMap_involution, ← map_add, hZ, towerMap_scalar]
  let g := (G).towerPoints L T (unitaryCurvePoint D C h)
  have he (t : ℝ) : ((G).baseChange L).pointsMap ((ComplexCoefficientCurve.eval t).restrictScalars L) g =
      (G).towerPoints L ℂ ((G).pointsMap (Complex.ofRealAm.restrictScalars ℚ) ((chart).symm ((j) (γ t)))) := by
    rw [← towerPoints_naturality]
    exact congrArg ((G).towerPoints L ℂ) (unitaryCurvePoint_eval D C h t)
  have hj : ((G).baseChange L).pointsMap (ComplexCoefficientCurve.jet.restrictScalars L) g =
      ((G).baseChange L).tangentPoint (towerMap L ℂ Z) 0 hZ' := by
    rw [← towerPoints_naturality]
    exact (congrArg ((G).towerPoints L (DualRing ℂ))
      (unitaryCurvePoint_jet D C h y hy hZ)).trans (towerPoints_tangentPoint D Z hZ hZ')
  have hLie : unitaryCoefficientLie D C ρ X = ρ.tangentDifferential (towerMap L ℂ Z) 0 hZ' := by
    change D.coefficientLie ρ ((φ).symm (harrisUnitaryLieInclusion n I X)) = _
    rw [hX, D.coefficientLie_apply, ρ.differential_apply]
    have hT : (D.complexTowerLie L ((1 : ℂ) ⊗ₜ[ℝ] Y)).val = towerMap L ℂ Z := by
      change towerMap L ℂ (D.complexLieLinear ((1 : ℂ) ⊗ₜ[ℝ] Y)) = _
      rw [D.complexLieLinear_tmul, one_smul]
      rfl
    refine ρ.tangentDifferential_congr _ _ hT ?_
    apply (((G).baseChange L).baseChange ℂ).lieMultiplier_eq (D.injective_algebraMap_complex L)
    simpa only [hT] using hZ'
  have hd := hasDerivAt_act_curve ρ g v ℓ
  simp only [he, hj, ← ρ.tangentDifferential_apply, ← hLie] at hd
  exact hd

/-- The unitary coefficient representation agrees with the actual coefficient action on the
compact subgroup of the multiplier-one pair. -/
theorem coefficientKRepresentation_unitaryCoefficientRepresentation
    (k : harrisUnitaryCompact n I d) :
    D.coefficientKRepresentation C ρ ((harrisNormOnePairInclusion D C).groupHom k) =
      unitaryCoefficientRepresentation D C ρ k.val :=
  rfl

local notation "Z₀" => (φ).symm (harrisSplitCentralLieGenerator n I)

private theorem lie_splitScalar_eq_zero (X : D.complexLieAlgebra) : ⁅X, Z₀⁆ = 0 := by
  apply (φ).injective
  change (φ) ⁅X, Z₀⁆ = (φ) 0
  rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply, map_zero]
  apply HarrisLieAlgebra.ext
  · change ((φ) X).factor * 2 - 2 * ((φ) X).factor = 0
    rw [mul_comm ((φ) X).factor, sub_self]
  · change ((φ) X).matrices * 1 - 1 * ((φ) X).matrices = 0
    rw [mul_one, one_mul, sub_self]

/-- The norm-one coefficient Lie action is irreducible. The omitted scalar direction acts
by scalars, so any invariant subspace for the restriction is invariant for the full Lie algebra. -/
theorem isIrreducible_unitaryCoefficientLie [FiniteDimensional L W] (hirr : IsIrreducibleCoefficient D ρ) :
    Langlands.Archimedean.IsIrreducibleLieRepresentation (unitaryCoefficientLie D C ρ) := by
  have hfull := isIrreducible_coefficientLie D C ρ hirr
  have hz : UniversalEnvelopingAlgebra.ι ℂ Z₀ ∈
      Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ D.complexLieAlgebra) :=
    Langlands.Algebra.LieCasimir.ι_mem_center_of_lie_eq_zero Z₀ (lie_splitScalar_eq_zero D C)
  obtain ⟨c, hc⟩ := D.coefficientLie_central_scalar C ρ hirr hz
  rw [UniversalEnvelopingAlgebra.lift_ι_apply] at hc
  refine ⟨hfull.1, fun V hV => hfull.2 V ?_⟩
  intro X x hx
  let Y := harrisUnitaryLieProjection n I ((φ) X)
  let a := ((φ) X).factor / 2
  have hX : (φ).symm (harrisUnitaryLieInclusion n I Y) + a • Z₀ = X := by
    apply (φ).injective
    change (φ) ((φ).symm (harrisUnitaryLieInclusion n I Y) + a • Z₀) = (φ) X
    rw [map_add, map_smul, LieEquiv.apply_symm_apply, LieEquiv.apply_symm_apply]
    exact harrisUnitaryLieInclusion_add_scalar ((φ) X)
  rw [← hX, map_add, map_smul, hc]
  change unitaryCoefficientLie D C ρ Y x + a • (c • x) ∈ V
  exact V.add_mem (hV Y x hx) (V.smul_mem a (V.smul_mem c hx))

end Langlands.Shimura.KottwitzReal
