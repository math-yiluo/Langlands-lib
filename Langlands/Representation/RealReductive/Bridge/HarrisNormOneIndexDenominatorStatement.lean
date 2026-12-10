import Langlands.Representation.RealReductive.Bridge.HarrisNormOneHermitianGradingStatement

/-! # The noncompact determinant on the Harris diagonal torus -/

noncomputable section

open NumberField
open scoped Classical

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

local notation "I" => (E →+* ℝ)
local notation "j₋" =>
  (⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt C.rank_gt_one) Nat.zero_lt_one⟩ : Fin n)

/-- In the Harris grading chart, the determinant on the negative part at a
diagonal point is the product over the positive noncompact roots evaluated
with inverse weights. -/
def HarrisNormOneIndexDenominatorStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  let S := harrisNormOneRealReductive D C
  ∀ (e : S.complexLieAlgebra ≃ₗ⁅ℂ⁆ (I → Matrix (Fin n) (Fin n) ℂ))
    (H : HermitianGrading S.harishChandraPair),
    e H.element = (fun τ => Matrix.diagonal (harrisNormOneGradingDiagonal D C τ)) →
    (∀ g X, e (S.complexAdjoint g X) =
      pointMatrices D C g.val * e X * pointMatrices D C g⁻¹.val) →
    ∀ (k : S.maximalCompact) (d : I → Fin n → ℂˣ),
    (∀ τ, pointMatrices D C k.val.val τ = Matrix.diagonal (fun i => (d τ i : ℂ))) →
    LinearMap.det ((1 : Module.End ℂ H.minus) - H.minusAd k) =
      ∏ j : {i : Fin n // i.val < n - 1},
        (1 - (d C.distinguished j₋ : ℂ) * (↑(d C.distinguished j.val)⁻¹ : ℂ))

end Langlands.RealReductive.Bridge
