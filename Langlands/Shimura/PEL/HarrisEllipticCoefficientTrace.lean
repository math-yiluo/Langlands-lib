import Langlands.Shimura.PEL.HarrisKottwitzStableInvariants

/-! # The algebraic coefficient trace on the Harris split diagonal torus -/

noncomputable section

open NumberField Algebra Matrix
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w a

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "I" => (E →+* ℝ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "V" => (ℂ ⊗[L] W)

private def complexCoefficientAction :
    AlgebraInvolution.Points σ ℂ →* Module.End ℂ V :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
    ((ρ.act ℂ).comp ((σ).towerPoints L ℂ))

omit [IsScalarTower E F A] in
/-- The coefficient trace is constant on real stable conjugacy classes. -/
theorem harrisCoefficientTrace_stable {γ δ : G} (h : IsStablyConjugate D γ δ) :
    LinearMap.trace ℂ V (D.coefficientRepresentation ρ γ) =
      LinearMap.trace ℂ V (D.coefficientRepresentation ρ δ) := by
  let j := (Algebra.ofId ℝ ℂ).restrictScalars ℚ
  change IsConj ((σ).pointsMap j γ) ((σ).pointsMap j δ) at h
  obtain ⟨k, hk⟩ := (complexCoefficientAction D ρ).map_isConj h
  have heq : D.coefficientRepresentation ρ δ =
      ↑k * D.coefficientRepresentation ρ γ * ↑k⁻¹ := by
    change (↑k * D.coefficientRepresentation ρ γ) =
      D.coefficientRepresentation ρ δ * ↑k at hk
    rw [hk, Units.mul_inv_cancel_right]
  rw [heq, LinearMap.trace_conj]

private def diagonalMatrixUnit (d : Fin n → ℂˣ) : Mˣ :=
  Units.map (Matrix.diagonalRingHom (Fin n) ℂ).toMonoidHom (MulEquiv.piUnits.symm d)

/-- Evaluate the actual complex coefficient action at the split diagonal coordinates. -/
def harrisSplitDiagonalCoefficientTrace (d : I → Fin n → ℂˣ) (c : ℂˣ) : ℂ :=
  LinearMap.trace ℂ V
    (complexCoefficientAction D ρ
      ((C.scalarGroupSplitting D.totallyRealBasis ℂ).symm
        ((fun τ => diagonalMatrixUnit (d τ)), c)))

/-- Compare the real coefficient trace with its split diagonal evaluation at
any real diagonal point in the same stable class. -/
def HarrisEllipticCoefficientTraceStatement : Prop :=
  ∀ (γ δ : G) (d : I → Fin n → ℂˣ), IsStablyConjugate D γ δ →
    (∀ τ, pointMatrices D C δ τ = diagonal (fun i => (d τ i : ℂ))) →
    LinearMap.trace ℂ V (D.coefficientRepresentation ρ γ) =
      harrisSplitDiagonalCoefficientTrace D C ρ d
        (Units.map Complex.ofRealHom.toMonoidHom (multiplier σ γ))

theorem harrisEllipticCoefficientTrace : HarrisEllipticCoefficientTraceStatement D C ρ := by
  intro γ δ d h hdiag
  rw [harrisCoefficientTrace_stable D ρ h, multiplier_eq_of_isStablyConjugate D h]
  let e := C.scalarGroupSplitting D.totallyRealBasis ℂ
  let j := (Algebra.ofId ℝ ℂ).restrictScalars ℚ
  have hsplit : e ((σ).pointsMap j δ) =
      ((fun τ => diagonalMatrixUnit (d τ)), Units.map Complex.ofRealHom.toMonoidHom
        (multiplier σ δ)) := by
    rw [scalarGroupSplitting_pointsMap_real D C]
    apply Prod.ext
    · funext τ
      apply Units.ext
      change pointMatrices D C δ τ = diagonal (fun i => (d τ i : ℂ))
      exact hdiag τ
    · rfl
  exact congrArg (fun x : AlgebraInvolution.Points σ ℂ =>
    LinearMap.trace ℂ V (complexCoefficientAction D ρ x)) (e.eq_symm_apply.mpr hsplit)

end Langlands.Shimura.KottwitzReal
