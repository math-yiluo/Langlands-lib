import Langlands.Representation.RealReductive.Bridge.HarrisNormOneRepresentationStatement

/-! # Comparison of the Harris and restricted Harish-Chandra modules -/

noncomputable section

open NumberField
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- The given compact and Lie comparisons intertwine the original and restricted
Harish-Chandra actions. The underlying comparison maps are the finite-vector identification
and the coefficient identification. -/
def HarrisNormOneModuleComparisonStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  let R := harrisSimilitude D C
  let S := harrisNormOneRealReductive D C
  ∀ (iK : S.maximalCompact →* D.archimedeanCentralizer C)
    (iL : S.complexLieAlgebra →ₗ⁅ℂ⁆ D.complexLieAlgebra)
    (d : S.lieAlgebra →ₗ⁅ℝ⁆ D.realLieAlgebra),
    (∀ k, (iK k).val = k.val.val) →
    (∀ X, iL ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] d X) →
    (∀ X, (S.exp X).val = D.pointsExp C (d X)) →
    (∀ P : RealRepresentation.{u,v,w,h} D C,
      let V := (harrisNormOneHilbertRepresentation D C P).toFrechet
      (∀ x : P.Space, x ∈ harishChandraSpace S V ↔ x ∈ P.finitePart.toSubmodule) →
      ∀ (κ : Representation ℂ S.maximalCompact (harishChandraSpace S V))
        (π : S.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace S V)),
        IsHarishChandraModuleOf S V κ π →
        ∃ e : harishChandraSpace S V ≃ₗ[ℂ] P.finitePart.toSubmodule,
          (∀ x, (e x).val = x.val) ∧
          (∀ k x, e (κ k x) = P.compactAction (iK k) (e x)) ∧
          (∀ X x, e (π X x) = P.lie (iL X) (e x))) ∧
    (∀ (F : HilbertRepresentation.{w,0} R.zeroGroup) (e : F.Space ≃ₗ[ℂ] ℂ ⊗[L] W),
      FiniteDimensional ℂ F.Space →
      (∀ g x, e (F.action g x) = D.coefficientRepresentation ρ g.val (e x)) →
      harishChandraSpace S F.toFrechet = ⊤ →
      ∀ (κ : Representation ℂ S.maximalCompact (harishChandraSpace S F.toFrechet))
        (π : S.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace S F.toFrechet)),
        IsHarishChandraModuleOf S F.toFrechet κ π →
        ∃ f : harishChandraSpace S F.toFrechet ≃ₗ[ℂ] ℂ ⊗[L] W,
          (∀ x, f x = e x.val) ∧
          (∀ k x, f (κ k x) = D.coefficientKRepresentation C ρ (iK k) (f x)) ∧
          (∀ X x, f (π X x) = D.coefficientLie ρ (iL X) (f x)))

end Langlands.RealReductive.Bridge
