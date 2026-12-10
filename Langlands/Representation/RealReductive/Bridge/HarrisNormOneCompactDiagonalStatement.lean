import Langlands.Representation.RealReductive.Bridge.HarrisNormOneScopeStatement
import Langlands.Shimura.PEL.HarrisRegularEllipticClasses

/-! # Compact diagonal representatives of the Harris regular elliptic classes -/

noncomputable section

open NumberField MeasureTheory
open Langlands.Shimura Langlands.Shimura.KottwitzReal

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "I" => (E →+* ℝ)

/-- In the Harris rank range the regular elliptic stable class has `n` ordinary
classes. Their norm-one representatives can be taken in the maximal compact
subgroup and ordered by the eigenvalue occupying the negative line. -/
def HarrisNormOneCompactDiagonalStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  let S := harrisNormOneRealReductive D C
  let e := normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)
  (3 ≤ n ∨ ∃ τ : I, τ ≠ C.distinguished) →
  ∀ (μ : Measure (normOne σ)) (γ : G) (M : StableClassMeasures D C μ γ),
    IsRegularSemisimple D C γ → IsElliptic D C γ →
    ∃ (d : I → Fin n → ℂˣ) (j : Fin M.size ≃ Fin n) (k : Fin n → S.maximalCompact),
      (∀ τ, Function.Injective (d τ)) ∧
      (∀ i τ, pointMatrices D C (k i).val.val τ =
        Matrix.diagonal (harrisDiagonalOrder C (fun τ a => (d τ a : ℂ)) i τ)) ∧
      (∀ i, IsConj (e (normalized σ (M.representatives i))) (k (j i)).val)

end Langlands.RealReductive.Bridge
