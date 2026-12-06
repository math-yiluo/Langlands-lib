import Langlands.Shimura.Unitary.HarrisNormalizedCochainForms
import Langlands.Shimura.Unitary.HarrisNormOneRealLieChart
import Langlands.Shimura.Coefficients.SimilitudeExponentialJet

/-! # The norm-one differential of the algebraic coefficients

For an algebraic representation `ρ` of the similitude group over a coefficient field `K`
embedded in `ℂ`, the coefficient system `ℂ ⊗_K W` carries the real point action
`coefficientRepresentation ρ` and its Lie action `coefficientLie ρ`. This module shows, for an
arbitrary family of Harris charts, that the Lie action restricted along the actual norm-one
pair inclusion is the differential of the real point action restricted along the norm-one
matrix group.
-/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField _root_.Algebra AlgebraInvolution
open scoped Classical TensorProduct Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [IsScalarTower E F A]
  [Module.Finite ℚ A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ)
  {K : Type} [Field K] [Algebra ℚ K] [Algebra K ℂ]
  {W : Type} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "M" => (I → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
local notation "R" => (ℝ ⊗[ℚ] A)
local notation "σℝ" => harrisArchimedeanInvolution (r + 1) I d
local notation "j" => (σℝ).unitaryInclusion
local notation "Gᵘ" => HarrisUnitaryGroup (r + 1) I d
local notation "inc" => D.actualUnitaryPairInclusion C
local notation "e" => D.realMatrixEquiv C
local notation "ν" => (D.rationalInvolution.baseChange ℝ).lieMultiplier D.injective_algebraMap_real

private local instance : Fintype I := Fintype.ofFinite I

omit [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [IsScalarTower E F A]
  [Module.Finite ℚ A] in
/-- A real-linear functional of the ambient matrix of a tangent curve has the derivative given
by the tangent vector. -/
private theorem hasDerivAt_linear_harrisUnitaryMatrix {γ : ℝ → Gᵘ}
    {X : HarrisUnitaryLieAlgebra (r + 1) I} (hγ : IsHarrisUnitaryTangent γ X) (L : M →ₗ[ℝ] ℂ) :
    HasDerivAt (fun t => L (harrisUnitaryMatrix (γ t))) (L X.matrices) 0 :=
  (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt 0 hγ.hasDerivAt_matrix

omit [NumberField E] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [IsScalarTower E F A] [Module.Finite ℚ A] in
/-- The inverse of a norm-one matrix is its signature adjoint. -/
private theorem harrisUnitaryMatrix_inv (u : Gᵘ) :
    harrisUnitaryMatrix u⁻¹ = σℝ (harrisUnitaryMatrix u) :=
  Units.inv_eq_of_mul_eq_one_right (((σℝ).mem_unitary_iff u.val).mp u.property)

omit [IsScalarTower ℚ F A] in
/-- The algebra coordinate of the real point of a norm-one matrix. -/
private theorem realElement_unitaryPoint (u : Gᵘ) :
    (C.realSimilitudesHomeomorph.symm (j u)).realElement = (e).symm (harrisUnitaryMatrix u) :=
  rfl

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] in
/-- The real point of a norm-one matrix has multiplier one. -/
private theorem multiplier_unitaryPoint (u : Gᵘ) :
    Points.multiplier D.rationalInvolution ℝ (C.realSimilitudesHomeomorph.symm (j u)) = 1 :=
  rfl

/-- The coefficient Lie action restricted along the actual norm-one pair inclusion. -/
abbrev unitaryCoefficientLie :=
  (D.coefficientLie ρ).comp (inc).lieHom

omit [IsScalarTower ℚ F A] in
/-- The coefficient Lie action, restricted along the actual norm-one pair inclusion, is the
differential of the coefficient action of the real points, restricted along the norm-one
matrix group. -/
theorem isHarrisUnitaryDifferential_coefficientLie :
    IsHarrisUnitaryDifferential
      (D.normalizedUnitaryCoefficientRep C (D.coefficientRepresentation ρ))
      (D.unitaryCoefficientLie C ρ) := by
  intro γ X hγ w ℓ
  let Y : HarrisUnitaryLieModel (r + 1) I d := ⟨X.matrices, hγ.mem_lieModel⟩
  let Xr : LinearMap.ker ν := (D.normOneRealLieChart C).symm Y
  have hY : D.normOneRealLieChart C Xr = Y := (D.normOneRealLieChart C).apply_symm_apply Y
  have heX : (e).symm X.matrices = (Xr.val : R) := by
    rw [AlgEquiv.symm_apply_eq, ← D.normOneRealLieChart_apply_coe C, hY]
  have hX : (inc).lieHom X = (1 : ℂ) ⊗ₜ[ℝ] Xr.val := by
    change (D.complexLieChartEquiv C).symm (harrisUnitaryLieInclusion (r + 1) I X) = _
    have h := D.normOneRealLieChart_complexInclusion C Xr
    rw [hY] at h
    rw [LieEquiv.symm_apply_eq, h]
    rfl
  have hskew : σℝ X.matrices = -X.matrices :=
    (mem_harrisUnitaryLieModel_iff (X := X.matrices)).mp hγ.mem_lieModel
  let g : ℝ → D.rationalInvolution.Points ℝ := fun t => C.realSimilitudesHomeomorph.symm (j (γ t))
  have hg0 : g 0 = 1 := by
    change C.realSimilitudesHomeomorph.symm (j (γ 0)) = 1
    rw [hγ.1, _root_.map_one, _root_.map_one]
  have hcurve : ∀ ℓ' : R →ₗ[ℝ] ℂ,
      HasDerivAt (fun t => ℓ' (g t).realElement) (ℓ' (Xr.val : R)) 0 := by
    intro ℓ'
    have h := hasDerivAt_linear_harrisUnitaryMatrix D C hγ (ℓ' ∘ₗ (e).symm.toLinearMap)
    rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, heX] at h
    exact h
  have hinv : ∀ ℓ' : R →ₗ[ℝ] ℂ,
      HasDerivAt (fun t => ℓ' ((g t)⁻¹).realElement) (-ℓ' (Xr.val : R)) 0 := by
    intro ℓ'
    have h := hasDerivAt_linear_harrisUnitaryMatrix D C hγ
      (ℓ' ∘ₗ (e).symm.toLinearMap ∘ₗ (σℝ).linear)
    have hval : ∀ t, ℓ' ((g t)⁻¹).realElement =
        (ℓ' ∘ₗ (e).symm.toLinearMap ∘ₗ (σℝ).linear) (harrisUnitaryMatrix (γ t)) := by
      intro t
      change ℓ' (C.realSimilitudesHomeomorph.symm (j (γ t)))⁻¹.realElement = _
      rw [← _root_.map_inv, ← _root_.map_inv, realElement_unitaryPoint, harrisUnitaryMatrix_inv]
      rfl
    have hder : (ℓ' ∘ₗ (e).symm.toLinearMap ∘ₗ (σℝ).linear) X.matrices = -ℓ' (Xr.val : R) := by
      change ℓ' ((e).symm (σℝ X.matrices)) = _
      rw [hskew, map_neg, heX, map_neg]
    rw [hder] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => hval t)
  have hν : HasDerivAt (fun t => ((Points.multiplier D.rationalInvolution ℝ (g t) : ℝ) : ℂ))
      ((lieScalar Xr.val.2 : ℝ) : ℂ) 0 := by
    have hs : lieScalar Xr.val.2 = 0 := by
      rw [← (D.rationalInvolution.baseChange ℝ).lieMultiplier_eq D.injective_algebraMap_real
        Xr.val (add_apply_eq_lieScalar Xr.val.2)]
      exact LinearMap.mem_ker.mp Xr.property
    have hconst : (fun t => ((Points.multiplier D.rationalInvolution ℝ (g t) : ℝ) : ℂ)) =
        fun _ => (1 : ℂ) := by
      funext t
      change ((Points.multiplier D.rationalInvolution ℝ
        (C.realSimilitudesHomeomorph.symm (j (γ t))) : ℝ) : ℂ) = 1
      rw [multiplier_unitaryPoint, Units.val_one, Complex.ofReal_one]
    rw [hconst, hs, Complex.ofReal_zero]
    exact hasDerivAt_const 0 (1 : ℂ)
  let b := Module.finBasis K (K ⊗[ℚ] A)
  have jet := D.coefficientCoordinateJet_of_hasDerivAt b Xr.val hg0 hcurve hinv hν
  have h := D.hasDerivAt_pair_coefficientRepresentation ρ b ((1 : ℂ) ⊗ₜ[ℝ] Xr.val) jet ℓ w
  rw [LieHom.comp_apply, hX]
  exact h

end Langlands.Shimura.CentralSimpleUnitaryData
