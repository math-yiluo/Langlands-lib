import Langlands.Representation.RealReductive.Bridge.HarrisNormOneScopeStatement
import Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentData
import Langlands.Representation.Archimedean.HermitianGrading
import Langlands.Representation.RealReductive.Pair

/-! # The Hermitian grading on the Harris norm-one realization -/

noncomputable section

open NumberField
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

omit [NumberField E] [NumberField.IsTotallyReal E]
    [NumberField F] [NumberField.IsTotallyComplex F] [Algebra.IsQuadraticExtension E F]
    [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
/-- The grading element has value `-1` on the negative line at the
distinguished place and `0` on all other coordinate lines. -/
def harrisNormOneGradingDiagonal (τ : E →+* ℝ) (i : Fin n) : ℂ :=
  if i.val < (if τ = C.distinguished then n - 1 else n) then 0 else -1

/-- In the Harris rank range the norm-one group has the Hermitian grading of
its matrix realization. The isomorphism extends the real matrix coordinates
and identifies the adjoint action with matrix conjugation. -/
def HarrisNormOneHermitianGradingStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  let S := harrisNormOneRealReductive D C
  (3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished) →
    ∃ (e : S.complexLieAlgebra ≃ₗ⁅ℂ⁆ ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ))
      (H : HermitianGrading S.harishChandraPair),
      e H.element = (fun τ => Matrix.diagonal (harrisNormOneGradingDiagonal D C τ)) ∧
      (∀ (z : ℂ) (X : S.lieAlgebra),
        e (z ⊗ₜ[ℝ] X) = z • harrisAmbientMatrices D C X) ∧
      (∀ g X, e (S.complexAdjoint g X) =
        pointMatrices D C g.val * e X * pointMatrices D C g⁻¹.val) ∧
      (∀ X, X ∈ S.kAlgebra ↔
        e X C.distinguished * signatureMatrix n (n - 1) =
          signatureMatrix n (n - 1) * e X C.distinguished) ∧
      (∀ X : S.lieAlgebra, SimilitudeAmbient.snd (X : SimilitudeAmbient A) = 0)

end Langlands.RealReductive.Bridge
