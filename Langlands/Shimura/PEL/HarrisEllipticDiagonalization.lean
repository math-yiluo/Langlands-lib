import Langlands.Shimura.PEL.HarrisKottwitzRankTwoExchange
import Langlands.Shimura.PEL.HarrisKottwitzStableClassEnumeration
import Langlands.Shimura.Unitary.SignatureEllipticStandardFrame

/-! # Diagonal representatives of Harris elliptic similitudes -/

noncomputable section

open NumberField Algebra Matrix
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "Gℂ" => AlgebraInvolution.Points σ ℂ
local notation "I" => (E →+* ℝ)
local notation "M₀" => Matrix (Fin n) (Fin n) ℂ
local notation "M" => (I → M₀)
local notation "r" τ:max => (if τ = C.distinguished then n - 1 else n)

/-- Diagonal tuples with squared norms equal to a common nonzero real multiplier
are the matrices of an actual Harris real point. -/
theorem exists_harris_diagonal_point (d : I → Fin n → ℂ) (c : ℝˣ)
    (hd : ∀ τ i, Complex.normSq (d τ i) = (c : ℝ)) :
    ∃ δ : G, multiplier σ δ = c ∧ ∀ τ, pointMatrices D C δ τ = diagonal (d τ) := by
  let N : M := fun τ => diagonal (d τ)
  have hN : N * harrisArchimedeanInvolution n I C.distinguished N =
      algebraMap ℝ M (c : ℝ) := by
    funext τ
    change diagonal (d τ) * signatureAdjoint n (r τ) (diagonal (d τ)) =
      algebraMap ℝ M₀ (c : ℝ)
    rw [signatureAdjoint_diagonal, diagonal_mul_diagonal]
    ext i j
    simp [algebraMap_matrix_apply, diagonal_apply, Complex.mul_conj, hd]
  obtain ⟨δ, hδ, hD⟩ := exists_point_of_mul_involution_eq_scalar D C N c hN
  exact ⟨δ, hδ, fun τ => congrFun hD τ⟩

/-- A semisimple elliptic Harris point is conjugate to a diagonal point whose
entries have squared norms equal to the original multiplier. -/
def HarrisEllipticDiagonalizationStatement : Prop :=
  ∀ γ : G, IsSemisimple D C γ → IsElliptic D C γ →
    ∃ (δ : G) (d : I → Fin n → ℂ), IsConj γ δ ∧
      (∀ τ, pointMatrices D C δ τ = diagonal (d τ)) ∧
      ∀ τ i, Complex.normSq (d τ i) = (multiplier σ γ : ℝ)

theorem harrisEllipticDiagonalization : HarrisEllipticDiagonalizationStatement D C := by
  intro γ hss he
  let c := multiplier σ γ
  have hframe (τ : I) := signatureEllipticStandardFrame (n := n) (r τ)
    (by split_ifs <;> omega) (pointMatrices D C γ τ) c c.ne_zero
    (congrFun (pointMatrices_similitude D C γ) τ) (hss τ) (he τ)
  choose U d hU hd using hframe
  obtain ⟨δ, -, hδ⟩ := exists_harris_diagonal_point D C d c hd
  refine ⟨δ, d, ?_, hδ, hd⟩
  symm
  apply isConj_of_placewise_signatureUnitary D C
  intro τ
  refine ⟨U τ, ?_⟩
  change (U τ).val.val * pointMatrices D C δ τ =
    pointMatrices D C γ τ * (U τ).val.val
  rw [hδ τ, hU τ]

private abbrev realToComplex : G →* Gℂ :=
  AlgebraInvolution.pointsMap σ ((Algebra.ofId ℝ ℂ).restrictScalars ℚ)

private theorem split_realToComplex (γ : G) :
    (C.scalarGroupSplitting D.totallyRealBasis ℂ) (realToComplex D γ) =
      ((fun τ => pointMatrixUnitAt D C γ τ),
        Units.map Complex.ofRealHom.toMonoidHom (multiplier σ γ)) := by
  apply Prod.ext
  · funext τ
    apply Units.ext
    let j := (Algebra.ofId ℝ ℂ).restrictScalars ℚ
    change (C.scalarMatrixEquiv D.totallyRealBasis ℂ
      (AlgebraInvolution.changeCoefficients j γ.realElement) τ).1 =
      D.realMatrixEquiv C γ.realElement τ
    generalize γ.realElement = x
    induction x using TensorProduct.inductionOn with
    | tmul t a =>
      rw [AlgebraInvolution.changeCoefficients_tmul, C.scalarMatrixEquiv_tmul]
      have ht : t ⊗ₜ[ℚ] a = t • ((1 : ℝ) ⊗ₜ[ℚ] a) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [ht, map_smul]
      change (t : ℂ) • (C.evaluation a τ).map (algebraMap ℂ ℂ) =
        t • C.realMatrixEquiv D.totallyRealBasis ((1 : ℝ) ⊗ₜ[ℚ] a) τ
      rw [C.realMatrixEquiv_one_tmul]
      ext i j
      simp [Matrix.smul_apply, Complex.real_smul]
    | add x y hx hy =>
      simp only [map_add, Pi.add_apply, Prod.fst_add, hx, hy]
  · exact Units.ext rfl

/-- The placewise complex matrix conjugacies and equality of multipliers lift
to conjugacy in the actual complex point group. -/
theorem isStablyConjugate_of_placewise_isConj {γ δ : G}
    (hc : multiplier σ γ = multiplier σ δ)
    (h : ∀ τ, IsConj (pointMatrixUnitAt D C γ τ) (pointMatrixUnitAt D C δ τ)) :
    IsStablyConjugate D γ δ := by
  let e := C.scalarGroupSplitting D.totallyRealBasis ℂ
  let x : (AlgebraInvolution.baseChange σ ℂ).similitudes := realToComplex D γ
  let y : (AlgebraInvolution.baseChange σ ℂ).similitudes := realToComplex D δ
  change IsConj x y
  have hsplit : IsConj (e x) (e y) := by
    choose k hk using fun τ => isConj_iff.mp (h τ)
    change IsConj ((C.scalarGroupSplitting D.totallyRealBasis ℂ) (realToComplex D γ))
      ((C.scalarGroupSplitting D.totallyRealBasis ℂ) (realToComplex D δ))
    rw [split_realToComplex, split_realToComplex, hc]
    refine isConj_iff.mpr ⟨(k, 1), Prod.ext (funext hk) ?_⟩
    simp
  have hback : IsConj (e.symm (e x)) (e.symm (e y)) := e.symm.toMonoidHom.map_isConj hsplit
  simpa only [e.symm_apply_apply] using hback

end Langlands.Shimura.KottwitzReal
