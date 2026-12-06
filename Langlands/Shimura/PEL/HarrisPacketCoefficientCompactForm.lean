import Langlands.Representation.Archimedean.TransposePairingRestriction
import Langlands.Representation.Archimedean.UnitaryFinitePolynomial
import Langlands.Shimura.Coefficients.SimilitudeOrbitDerivative
import Langlands.Shimura.PEL.HarrisPacketCoefficientCompactAction
import Langlands.Shimura.PEL.HarrisPacketSummandDistinguishedCasimir
import Langlands.Shimura.Unitary.RationalScalarExtension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The compact form on the Harris coefficient representation -/

noncomputable section

open NumberField Algebra Langlands.Archimedean MeasureTheory
open LieAlgebra.SpecialLinear (sl)
open scoped Classical TensorProduct Matrix Matrix.Norms.Operator InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  (L : Type) [Field L] [Algebra ℚ L] [Algebra L ℂ]

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "B" => Matrix (Fin n) (Fin n) ℂ
local notation "S" => (ℂ ⊗[L] (L ⊗[ℚ] A))
local notation "σ" => D.rationalInvolution
local notation "σL" => (σ).baseChange L
local notation "τ" => (σL).baseChange ℂ
local notation "G" => (σL).Points ℂ
local notation "e" => harrisPacketCoefficientMatrixChart D C L
local notation "j" => harrisPacketDistinguishedLie D C
local notation "φ" => D.complexLieChartEquiv C
local notation "ν" => (τ).lieMultiplier (D.injective_algebraMap_complex L)
local notation "θ" => ComplexMatrix.signatureTransposeInvolution ℂ n
local notation "r" i:arg => (if i = d then n - 1 else n)

private theorem scalarMatrix_first_changeCoefficients (x : ℝ ⊗[ℚ] A) (i : I) :
    (C.scalarMatrixEquiv D.totallyRealBasis ℂ
      (changeCoefficients ((Algebra.ofId ℝ ℂ).restrictScalars ℚ) x) i).1 =
      D.realMatrixEquiv C x i := by
  induction x using TensorProduct.inductionOn with
  | tmul t b =>
      rw [changeCoefficients_tmul, C.scalarMatrixEquiv_tmul]
      rw [show t ⊗ₜ[ℚ] b = t • ((1 : ℝ) ⊗ₜ[ℚ] b) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
      rw [map_smul]
      change (t : ℂ) • (C.evaluation b i).map (algebraMap ℂ ℂ) =
        t • C.realMatrixEquiv D.totallyRealBasis ((1 : ℝ) ⊗ₜ[ℚ] b) i
      rw [C.realMatrixEquiv_one_tmul]
      ext p q
      rfl
  | add x y hx hy =>
      simp only [_root_.map_add, Pi.add_apply, Prod.fst_add, hx, hy]

private theorem complexTowerLie_chart_first (X : D.complexLieAlgebra) (i : I) :
    (e (D.complexTowerLie L X : S) i).1 = (φ X).matrices i := by
  have undo (s : ℂ ⊗[ℚ] A) :
      (baseChangeTowerEquiv ℚ L ℂ A).symm (towerMap L ℂ s) = s := by
    rw [← baseChangeTowerEquiv_toAlgHom_eq_towerMap]
    exact (baseChangeTowerEquiv ℚ L ℂ A).symm_apply_apply s
  change (C.scalarMatrixEquiv D.totallyRealBasis ℂ
    ((baseChangeTowerEquiv ℚ L ℂ A).symm (towerMap L ℂ (D.complexLieLinear X))) i).1 = _
  rw [undo]
  induction X using TensorProduct.inductionOn with
  | tmul z Y =>
      rw [D.complexLieLinear_tmul, D.complexLieChartEquiv_tmul, map_smul]
      change z • (C.scalarMatrixEquiv D.totallyRealBasis ℂ (D.realLieToComplex Y) i).1 =
        z • D.realMatrixEquiv C Y i
      exact congrArg (z • ·) (scalarMatrix_first_changeCoefficients D C (Y : ℝ ⊗[ℚ] A) i)
  | add X Y hX hY =>
      simp only [map_add, Pi.add_apply, Prod.fst_add, hX, hY]
      rfl

private theorem complexTowerLie_multiplier (X : D.complexLieAlgebra) :
    ν (D.complexTowerLie L X) = (φ X).factor := by
  induction X using TensorProduct.inductionOn with
  | tmul z Y =>
      rw [D.complexLieChartEquiv_tmul]
      let μ := ((σ).baseChange ℝ).lieMultiplier D.injective_algebraMap_real Y
      let f := (Algebra.ofId ℝ ℂ).restrictScalars ℚ
      have hY : (Y : ℝ ⊗[ℚ] A) + (σ).baseChange ℝ (Y : ℝ ⊗[ℚ] A) =
          algebraMap ℝ (ℝ ⊗[ℚ] A) μ :=
        ((σ).baseChange ℝ).add_apply_eq_lieMultiplier D.injective_algebraMap_real Y
      have h : (D.complexTowerLie L (z ⊗ₜ[ℝ] Y) : S) =
          z • towerMap L ℂ (changeCoefficients f (Y : ℝ ⊗[ℚ] A)) := by
        change towerMap L ℂ (D.complexLieLinear (z ⊗ₜ[ℝ] Y)) = _
        rw [D.complexLieLinear_tmul, AlgHom.map_smul_of_tower]
        rfl
      change ν (D.complexTowerLie L (z ⊗ₜ[ℝ] Y)) = z * (μ : ℂ)
      apply (τ).lieMultiplier_eq (D.injective_algebraMap_complex L)
      rw [h, (τ).apply_smul, ← smul_add, ← towerMap_involution, ← _root_.map_add,
        ← changeCoefficients_involution, ← _root_.map_add, hY, changeCoefficients_scalar,
        towerMap_scalar, Algebra.smul_def, ← _root_.map_mul]
      rfl
  | add X Y hX hY =>
      simp only [map_add, hX, hY]
      rfl

private theorem coefficientMatrix_involution (x : S) :
    e ((τ) x) = harrisScalarMatrixInvolution ℂ n I d (e x) := by
  let g := baseChangeTowerEquiv ℚ L ℂ A
  have hg : g.symm ((τ) x) = (σ).baseChange ℂ (g.symm x) :=
    equiv_symm_involution _ _ g (baseChangeTowerEquiv_involution L ℂ σ) x
  change C.scalarMatrixEquiv D.totallyRealBasis ℂ (g.symm ((τ) x)) = _
  rw [hg]
  exact C.scalarMatrixEquiv_involution ℂ D.totallyRealBasis (g.symm x)

private theorem distinguishedTowerLie (X : sl (Fin n) ℂ) :
    ν (D.complexTowerLie L (j X)) = 0 ∧
      ∀ i : I, e (D.complexTowerLie L (j X) : S) i =
        let U := (Pi.single d (X : B) : I → B) i
        (U, -θ (r i) U) := by
  let Y := D.complexTowerLie L (j X)
  have hj : φ (j X) = harrisDistinguishedLie d X := (φ).apply_symm_apply _
  have hν : ν Y = 0 := by
    rw [complexTowerLie_multiplier D C L, hj]
    rfl
  refine ⟨hν, fun i => Prod.ext ?_ ?_⟩
  · rw [complexTowerLie_chart_first D C L, hj]
    exact congrFun (harrisDistinguishedLie_matrices d X) i
  · have hm := (τ).add_apply_eq_lieMultiplier (D.injective_algebraMap_complex L) Y
    rw [hν, map_zero] at hm
    have hs := congrArg (fun x : S => (e x i).2) hm
    simp only [map_add, map_zero, Pi.add_apply, Pi.zero_apply, Prod.snd_add, Prod.snd_zero,
      coefficientMatrix_involution D C L] at hs
    change (e (Y : S) i).2 + (ComplexMatrix.scalarSignatureInvolution ℂ n (r i)
      (e (Y : S) i)).2 = 0 at hs
    rw [ComplexMatrix.scalarSignatureInvolution_apply] at hs
    rw [complexTowerLie_chart_first D C L, hj,
      harrisDistinguishedLie_matrices] at hs
    exact eq_neg_of_add_eq_zero_left hs

private def coefficientFactorExp (X : sl (Fin n) ℂ) (t : ℝ) : G :=
  harrisPacketCoefficientGLFactor D C L (matrixExponentialGL ℂ n (t • (X : B)))

private theorem coefficientFactorExp_zero (X : sl (Fin n) ℂ) :
    coefficientFactorExp D C L X 0 = 1 := by
  have h : matrixExponentialGL ℂ n (0 : B) = 1 := by
    apply Units.ext
    simp [matrixExponentialGL_coe]
  rw [coefficientFactorExp, zero_smul, h, _root_.map_one]

private theorem coefficientFactorExp_inv (X : sl (Fin n) ℂ) (t : ℝ) :
    (coefficientFactorExp D C L X t)⁻¹ = coefficientFactorExp D C L (-X) t := by
  rw [coefficientFactorExp, coefficientFactorExp, ← map_inv, matrixExponentialGL_inv]
  change harrisPacketCoefficientGLFactor D C L (matrixExponentialGL ℂ n (-(t • (X : B)))) =
    harrisPacketCoefficientGLFactor D C L (matrixExponentialGL ℂ n (t • -(X : B)))
  rw [smul_neg]

private theorem hasDerivAt_coefficientFactorExp (X : sl (Fin n) ℂ) (ℓ : S →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t => ℓ ((coefficientFactorExp D C L X t).val.1 : S))
      (ℓ (D.complexTowerLie L (j X) : S)) 0 := by
  let Y := D.complexTowerLie L (j X)
  let : Fintype I := Fintype.ofFinite I
  let T := I → B × B
  let f : T →L[ℝ] ℂ := ((ℓ.comp (e).symm.toLinearMap).toContinuousLinearMap).restrictScalars ℝ
  have hd : HasDerivAt (fun t => e ((coefficientFactorExp D C L X t).val.1 : S))
      (e (Y : S)) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    rw [(distinguishedTowerLie D C L X).2 i]
    simp only [coefficientFactorExp, harrisPacketCoefficientGLFactor_matrices]
    by_cases hi : i = d
    · subst i
      simp only [Pi.mulSingle_eq_same, Pi.single_eq_same]
      let hθ : B →L[ℝ] B := ((θ (r d)).linear.toContinuousLinearMap).restrictScalars ℝ
      have hp (U : B) : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • U)) U 0 := by
        simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
          (hasDerivAt_exp_smul_const U (0 : ℝ))
      have hn := hθ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hp (-(X : B)))
      change HasDerivAt (fun t => (θ (r d)).linear (NormedSpace.exp (t • -(X : B))))
        ((θ (r d)).linear (-(X : B))) 0 at hn
      simpa only [matrixExponentialGL_coe, matrixExponentialGL_inv, ← smul_neg,
        map_neg, ComplexMatrix.signatureTransposeInvolution_apply] using (hp (X : B)).prodMk hn
    · simp only [Pi.mulSingle_eq_of_ne hi, Pi.single_eq_of_ne hi, Units.val_one, inv_one,
        map_zero, neg_zero]
      exact hasDerivAt_const _ _
  have h := f.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  change HasDerivAt (fun t => ℓ ((e).symm (e ((coefficientFactorExp D C L X t).val.1 : S))))
    (ℓ ((e).symm (e (Y : S)))) 0 at h
  simpa only [AlgEquiv.symm_apply_apply] using h

private theorem coefficientFactorExp_jet {ι : Type} [Fintype ι]
    (b : Module.Basis ι L (L ⊗[ℚ] A)) (X : sl (Fin n) ℂ) :
    (σL).SimilitudeCoordinateJet b (coefficientFactorExp D C L X)
      ((σL).pointsMap (dualNumberCoordinateMap L) (D.coefficientTangentPoint (j X))) 0 := by
  let g := coefficientFactorExp D C L X
  let Y := D.complexTowerLie L (j X)
  let q := D.coefficientTangentPoint (K := L) (j X)
  let R := DualRing ℂ
  let f := dualNumberCoordinateMap L
  let b₀ := Algebra.TensorProduct.basis ℂ b
  let b₁ := Algebra.TensorProduct.basis R b
  have hg : g 0 = 1 := coefficientFactorExp_zero D C L X
  have hm (t : ℝ) : Points.multiplier (σL) ℂ (g t) = 1 :=
    harrisPacketCoefficientGLFactor_multiplier D C L _
  have hν : ν Y = 0 := (distinguishedTowerLie D C L X).1
  have hone (i : ι) : b₁.coord i 1 = algebraMap ℂ R (b₀.coord i 1) := by
    have h := coordinate_changeCoefficients b (DualRing.inl : ℂ →ₐ[L] R) (1 : S) i
    rw [_root_.map_one] at h
    exact h
  have heps (i : ι) : b₁.coord i ((DualRing.eps : R) • dualInclusion (Y : S)) =
      (b₀.coord i (Y : S)) • (DualRing.eps : R) := by
    rw [map_smul]
    change (DualRing.eps : R) * coordinate b (dualInclusion (Y : S)) i = _
    rw [coordinate_changeCoefficients]
    exact DualRing.eps_mul_algebraMap _
  intro i
  have hmap : (σL).similitudeValues b ((σL).pointsMap f q) i =
      f ((σL).similitudeValues b q i) := by
    cases i with
    | unit i => exact coordinate_changeCoefficients b f _ i
    | unitInv i => exact coordinate_changeCoefficients b f _ i
    | multiplier => rfl
    | multiplierInv => rfl
  rw [hmap]
  cases i with
  | unit i =>
      change DualRing.fst (b₁.coord i (1 + (DualRing.eps : R) • dualInclusion (Y : S))) =
        b₀.coord i ((g 0).val.1 : S) ∧
        HasDerivAt (fun t => b₀.coord i ((g t).val.1 : S))
          (DualRing.snd (b₁.coord i (1 + (DualRing.eps : R) • dualInclusion (Y : S)))) 0
      rw [map_add, hone, heps, ← DualRing.mk, DualRing.fst_mk, DualRing.snd_mk, hg]
      exact ⟨rfl, hasDerivAt_coefficientFactorExp D C L X (b₀.coord i)⟩
  | unitInv i =>
      change DualRing.fst (b₁.coord i (1 - (DualRing.eps : R) • dualInclusion (Y : S))) =
        b₀.coord i (((g 0)⁻¹).val.1 : S) ∧
        HasDerivAt (fun t => b₀.coord i (((g t)⁻¹).val.1 : S))
          (DualRing.snd (b₁.coord i (1 - (DualRing.eps : R) • dualInclusion (Y : S)))) 0
      rw [map_sub, hone, heps, sub_eq_add_neg, ← neg_smul, ← DualRing.mk,
        DualRing.fst_mk, DualRing.snd_mk, hg, inv_one]
      refine ⟨rfl, ?_⟩
      have hd := hasDerivAt_coefficientFactorExp D C L (-X) (b₀.coord i)
      rw [map_neg, map_neg] at hd
      change HasDerivAt _ (b₀.coord i (-(Y : S))) 0 at hd
      simpa only [g, coefficientFactorExp_inv, map_neg] using hd
  | multiplier =>
      change (1 + ν Y • (DualRing.eps : R)).fst = (Points.multiplier (σL) ℂ (g 0) : ℂ) ∧
        HasDerivAt (fun t => (Points.multiplier (σL) ℂ (g t) : ℂ))
          (1 + ν Y • (DualRing.eps : R)).snd 0
      simp only [hν, hm, zero_smul, add_zero, Units.val_one, DualRing.fst_one, DualRing.snd_one]
      exact ⟨trivial, hasDerivAt_const _ _⟩
  | multiplierInv =>
      change (1 - ν Y • (DualRing.eps : R)).fst =
          ((Points.multiplier (σL) ℂ (g 0))⁻¹ : ℂˣ) ∧
        HasDerivAt (fun t => (((Points.multiplier (σL) ℂ (g t))⁻¹ : ℂˣ) : ℂ))
          (1 - ν Y • (DualRing.eps : R)).snd 0
      simp only [hν, hm, zero_smul, sub_zero, inv_one, Units.val_one, DualRing.fst_one,
        DualRing.snd_one]
      exact ⟨trivial, hasDerivAt_const _ _⟩

private def compactCoefficientExp (X : sl (Fin n) ℂ) (hX : (X : B) ∈ skewAdjoint B)
    (t : ℝ) : Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨NormedSpace.exp (t • (X : B)),
    NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.smul_mem t hX)⟩

@[simp] private theorem compactCoefficientExp_zero (X : sl (Fin n) ℂ)
    (hX : (X : B) ∈ skewAdjoint B) :
    compactCoefficientExp X hX 0 = 1 := by
  apply Subtype.ext
  change NormedSpace.exp ((0 : ℝ) • (X : B)) = 1
  rw [zero_smul, NormedSpace.exp_zero]

variable {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : AlgebraInvolution.AlgebraicRepresentation (D.rationalInvolution.baseChange L) W)

private theorem hasDerivAt_pair_compactCoefficientExp (X : sl (Fin n) ℂ)
    (hX : (X : B) ∈ skewAdjoint B)
    (x : ℂ ⊗[L] W) (ℓ : ℂ ⊗[L] W →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t => ℓ (harrisPacketCoefficientCompactAction D C L ρ
      (compactCoefficientExp X hX t) x)) (ℓ (D.coefficientLie ρ (j X) x)) 0 := by
  let : Module.Finite ℚ A := D.finite_rat
  have hu (t : ℝ) : Unitary.toUnits (compactCoefficientExp X hX t) =
      matrixExponentialGL ℂ n (t • (X : B)) := Units.ext rfl
  have hg (t : ℝ) : harrisPacketCoefficientCompactAction D C L ρ
      (compactCoefficientExp X hX t) x = ρ.act ℂ (coefficientFactorExp D C L X t) x := by
    change ρ.act ℂ (harrisPacketCoefficientGLFactor D C L
      (Unitary.toUnits (compactCoefficientExp X hX t))) x = _
    rw [hu]
    rfl
  simp only [hg]
  let b := Module.finBasis L (L ⊗[ℚ] A)
  have hd := ρ.hasDerivAt_pair_act_of_coordinateJet b (coefficientFactorExp_jet D C L b X) ℓ x
  simpa only [CentralSimpleUnitaryData.coefficientTangentPoint,
    D.act_tangentPoint_coefficientLie, _root_.map_add, dualSnd_dualIncl, dualSnd_dualEps,
    zero_add] using hd

variable [FiniteDimensional L W]

local notation "ξ" => (ℂ ⊗[L] W)
local notation "U" => Matrix.unitaryGroup (Fin n) ℂ
local notation "P" => (harrisPacketCoefficientCompactAction D C L ρ)
local notation "μ" => (Measure.haar : Measure U)

private def coefficientEuclideanEquiv :
    ξ ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ ξ)) :=
  (Module.finBasis ℂ ξ).equivFun.trans (WithLp.linearEquiv 2 ℂ _).symm

private def compactCoefficientPair (x y : ξ) (k : U) : ℂ :=
  let action := harrisPacketCoefficientCompactAction D C L ρ
  ⟪coefficientEuclideanEquiv L (action k⁻¹ x), coefficientEuclideanEquiv L (action k⁻¹ y)⟫_ℂ

set_option synthInstance.maxHeartbeats 100000 in
private theorem continuous_compactCoefficientPair (x y : ξ) :
    Continuous (compactCoefficientPair D C L ρ x y) := by
  let : TopologicalSpace ξ := moduleTopology ℂ ξ
  let : IsModuleTopology ℂ ξ := ⟨rfl⟩
  have hb : Continuous (coefficientEuclideanEquiv L (W := W)) :=
    IsModuleTopology.continuous_of_linearMap (coefficientEuclideanEquiv L (W := W)).toLinearMap
  exact (hb.comp ((continuous_harrisPacketCoefficientCompactAction_orbit D C L ρ x).comp
    continuous_inv)).inner
      (hb.comp ((continuous_harrisPacketCoefficientCompactAction_orbit D C L ρ y).comp
        continuous_inv))

private theorem integrable_compactCoefficientPair (x y : ξ) :
    Integrable (compactCoefficientPair D C L ρ x y) μ :=
  (continuous_compactCoefficientPair D C L ρ x y).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private def compactCoefficientAverage (x y : ξ) : ℂ :=
  ∫ k, compactCoefficientPair D C L ρ x y k ∂μ

private theorem compactCoefficientPair_self_nonneg (x : ξ) (k : U) :
    0 ≤ (compactCoefficientPair D C L ρ x x k).re := by
  let v := coefficientEuclideanEquiv L (P k⁻¹ x)
  change 0 ≤ RCLike.re ⟪v, v⟫_ℂ
  exact inner_self_nonneg (𝕜 := ℂ)

/-- A positive Hermitian form on the coefficient module, obtained by averaging
the basis inner product over the ordinary unitary group at the distinguished place. -/
@[instance_reducible]
def harrisPacketCoefficientCompactForm : InnerProductSpace.Core ℂ ξ where
  inner := compactCoefficientAverage D C L ρ
  conj_inner_symm x y := by
    unfold compactCoefficientAverage
    rw [← integral_conj]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun k => inner_conj_symm _ _
  re_inner_nonneg x := by
    unfold compactCoefficientAverage
    rw [← integral_re (integrable_compactCoefficientPair D C L ρ x x)]
    exact integral_nonneg (compactCoefficientPair_self_nonneg D C L ρ x)
  add_left x y z := by
    unfold compactCoefficientAverage
    rw [← integral_add (integrable_compactCoefficientPair D C L ρ x z)
      (integrable_compactCoefficientPair D C L ρ y z)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun k => by
      simp only [compactCoefficientPair, map_add, inner_add_left]
  smul_left x y c := by
    unfold compactCoefficientAverage
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun k => by
      simp only [compactCoefficientPair, map_smul, inner_smul_left]
  definite x hx := by
    by_contra hn
    have hcont := Complex.continuous_re.comp (continuous_compactCoefficientPair D C L ρ x x)
    have hint := (integrable_compactCoefficientPair D C L ρ x x).re
    have hp : (compactCoefficientPair D C L ρ x x (1 : U)).re ≠ 0 := by
      have hv : coefficientEuclideanEquiv L x ≠ 0 := fun h =>
        hn ((coefficientEuclideanEquiv L).injective (h.trans (_root_.map_zero _).symm))
      simp only [compactCoefficientPair, inv_one, _root_.map_one, Module.End.one_apply]
      change RCLike.re ⟪coefficientEuclideanEquiv L x, coefficientEuclideanEquiv L x⟫_ℂ ≠ 0
      rw [inner_self_eq_norm_sq]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    have hpos : 0 < ∫ k, RCLike.re (compactCoefficientPair D C L ρ x x k) ∂μ :=
      integral_pos_of_integrable_nonneg_nonzero hcont hint
        (compactCoefficientPair_self_nonneg D C L ρ x) hp
    rw [integral_re (integrable_compactCoefficientPair D C L ρ x x)] at hpos
    change 0 < (compactCoefficientAverage D C L ρ x x).re at hpos
    rw [hx, Complex.zero_re] at hpos
    exact (lt_irrefl _ hpos)

/-- Averaging makes the distinguished compact action preserve the coefficient form. -/
theorem harrisPacketCoefficientCompactForm_invariant (g : U) (x y : ξ) :
    let b := harrisPacketCoefficientCompactForm D C L ρ
    b.inner (P g x) (P g y) = b.inner x y := by
  change compactCoefficientAverage D C L ρ (P g x) (P g y) =
    compactCoefficientAverage D C L ρ x y
  let f := compactCoefficientPair D C L ρ x y
  have h (k : U) : compactCoefficientPair D C L ρ (P g x) (P g y) k =
      f (g⁻¹ * k) := by
    have hact (z : ξ) : P k⁻¹ (P g z) = P (g⁻¹ * k)⁻¹ z := by
      simp only [mul_inv_rev, inv_inv, _root_.map_mul, Module.End.mul_apply]
    simp only [compactCoefficientPair, f, hact]
  simp only [compactCoefficientAverage, h]
  exact integral_mul_left_eq_self f g⁻¹

private theorem core_skew_of_pair_derivatives
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (b : InnerProductSpace.Core ℂ V) (g : ℝ → V → V) (T : V → V)
    (hzero : ∀ z, g 0 z = z)
    (hinv : ∀ t x y, b.inner (g t x) (g t y) = b.inner x y)
    (hderiv : ∀ z (ℓ : V →ₗ[ℂ] ℂ), HasDerivAt (fun t => ℓ (g t z)) (ℓ (T z)) 0)
    (x y : V) :
    b.inner (T x) y + b.inner x (T y) = 0 := by
  let : InnerProductSpace.Core ℂ V := b
  let : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℂ V)
  let : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V
  let c := (Module.finBasis ℂ V).equivFun
  let f := (c.symm.toLinearMap.toContinuousLinearMap).restrictScalars ℝ
  have hd (z : V) : HasDerivAt (fun t => g t z) (T z) 0 := by
    have hv : HasDerivAt (fun t => c (g t z)) (c (T z)) 0 := by
      apply hasDerivAt_pi.mpr
      intro i
      exact hderiv z ((Module.finBasis ℂ V).coord i)
    have h := f.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hv
    change HasDerivAt (fun t => c.symm (c (g t z))) (c.symm (c (T z))) 0 at h
    simpa only [LinearEquiv.symm_apply_apply] using h
  have h := (hd x).inner (hd y) (𝕜 := ℂ)
  have hconst : (fun t => ⟪g t x, g t y⟫_ℂ) = fun _ => b.inner x y :=
    funext fun t => hinv t x y
  rw [hconst] at h
  simpa only [hzero, add_comm] using h.unique (hasDerivAt_const (0 : ℝ) (b.inner x y))

/-- On the coefficient module, the distinguished traceless skew-Hermitian matrices
act by skew-adjoint operators for the compact form. -/
theorem harrisPacketCoefficientCompactForm_skew (X : sl (Fin n) ℂ)
    (hX : (X : B)ᴴ = -(X : B)) (x y : ξ) :
    let b := harrisPacketCoefficientCompactForm D C L ρ
    b.inner (D.coefficientLie ρ (j X) x) y + b.inner x (D.coefficientLie ρ (j X) y) = 0 := by
  have hs : (X : B) ∈ skewAdjoint B := skewAdjoint.mem_iff.mpr
    ((Matrix.star_eq_conjTranspose _).trans hX)
  have hzero (z : ξ) : P (compactCoefficientExp X hs 0) z = z := by
    simp only [compactCoefficientExp_zero, _root_.map_one, Module.End.one_apply]
  exact core_skew_of_pair_derivatives (harrisPacketCoefficientCompactForm D C L ρ)
    (fun t z => P (compactCoefficientExp X hs t) z) (D.coefficientLie ρ (j X))
    hzero (fun t => harrisPacketCoefficientCompactForm_invariant D C L ρ
      (compactCoefficientExp X hs t))
    (hasDerivAt_pair_compactCoefficientExp D C L ρ X hs) x y

end Langlands.Shimura.KottwitzReal
