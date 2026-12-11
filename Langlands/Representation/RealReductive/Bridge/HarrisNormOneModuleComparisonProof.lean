import Langlands.Representation.RealReductive.Bridge.HarrisNormOneModuleComparisonStatement
import Langlands.Shimura.Coefficients.SimilitudeExponentialJet
import Langlands.Representation.RealReductive.SmoothVectorsLie

/-! # Differentiation for the restricted Harish-Chandra modules -/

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

local notation "R" => harrisSimilitude D C
local notation "S" => harrisNormOneRealReductive D C

set_option maxHeartbeats 600000 in
/-- The compact actions are restrictions and the differentiated actions are obtained
from the same real exponential curves. -/
theorem harrisNormOneModuleComparison : HarrisNormOneModuleComparisonStatement.{u,v,w,a,h} D C ρ := by
  let : Module.Finite ℚ A := D.finite_rat
  intro iK iL d hk hl hexp
  have hcurve (t : ℝ) (X : (S).lieAlgebra) :
      ((S).exp (t • X)).val = D.pointsExp C (t • d X) := by
    rw [hexp, map_smul]
  constructor
  · intro P V hspace κ π hHC
    let e : harishChandraSpace S V ≃ₗ[ℂ] P.finitePart.toSubmodule :=
      LinearEquiv.ofEq _ _ (Submodule.ext hspace)
    have he (x : harishChandraSpace S V) : (e x).val = x.val := rfl
    refine ⟨e, he, ?_, ?_⟩
    · intro k x
      apply Subtype.ext
      rw [he, hHC.1]
      change P.action k.val.val x.val = P.action (iK k).val (e x).val
      rw [hk, he]
    · have hreal (X : (S).lieAlgebra) (x : harishChandraSpace S V) :
          e (π ((1 : ℂ) ⊗ₜ[ℝ] X) x) = P.lie (iL ((1 : ℂ) ⊗ₜ[ℝ] X)) (e x) := by
        apply Subtype.ext
        rw [he, hHC.2.1, hl]
        apply HasLieDerivativeFrechet.lieDerivativeFrechet_eq
        have hd := P.differentiates (d X) (e x)
        have hfun : (fun t : ℝ => V.action ((S).exp (t • X)) x.val) =
            fun t => P.action (D.pointsExp C (t • d X)) (e x).val := by
          funext t
          change P.action ((S).exp (t • X)).val x.val = _
          rw [hcurve, he]
        rw [← hfun] at hd
        simpa only [HasLieDerivativeFrechet, zero_smul, (S).exp_zero, map_one,
          one_apply_eq_self, zero_add] using! hd.tendsto_slope_zero
      intro X x
      induction X using TensorProduct.inductionOn with
      | tmul z X =>
        rw [TensorProduct.tmul_eq_smul_one_tmul]
        simp only [map_smul, LinearMap.smul_apply, hreal]
      | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]
  · intro F e hfd hact hspace κ π hHC
    let : FiniteDimensional ℂ F.Space := hfd
    let f : harishChandraSpace S F.toFrechet ≃ₗ[ℂ] ℂ ⊗[L] W :=
      (LinearEquiv.ofEq _ _ hspace).trans (Submodule.topEquiv.trans e)
    have hf (x : harishChandraSpace S F.toFrechet) : f x = e x.val := rfl
    refine ⟨f, hf, ?_, ?_⟩
    · intro k x
      rw [hf, hHC.1, hf, D.coefficientKRepresentation_apply, hk]
      exact hact k.val x.val
    · have hreal (X : (S).lieAlgebra) (x : harishChandraSpace S F.toFrechet) :
          f (π ((1 : ℂ) ⊗ₜ[ℝ] X) x) = D.coefficientLie ρ (iL ((1 : ℂ) ⊗ₜ[ℝ] X)) (f x) := by
        rw [hf, hHC.2.1, hf, hl]
        apply sub_eq_zero.mp
        apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
        intro φ
        let ℓ : StrongDual ℂ F.Space := (φ.comp e.toLinearMap).toContinuousLinearMap
        have hd := (hasLieDerivativeFrechet_of_mem x.prop.2 X).hasDerivAt ℓ 1
        have he := D.hasDerivAt_pair_coefficientRepresentation_pointsExp C ρ (d X) φ (e x.val)
        have hfun : (fun t : ℝ => ℓ (F.toFrechet.action (1 * (S).exp (t • X)) x.val)) =
            fun t => φ (D.coefficientRepresentation ρ (D.pointsExp C (t • d X)) (e x.val)) := by
          funext t
          rw [one_mul]
          have hpoint := hact ((S).exp (t • X)) (show F.Space from x.val)
          rw [hcurve] at hpoint
          exact congrArg (fun y => φ y) hpoint
        have hu := (hd.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => congrFun hfun.symm t)).unique he
        simp only [map_one, one_apply_eq_self] at hu
        rw [map_sub]
        exact sub_eq_zero.mpr hu
      intro X x
      induction X using TensorProduct.inductionOn with
      | tmul z X =>
        rw [TensorProduct.tmul_eq_smul_one_tmul]
        simp only [map_smul, LinearMap.smul_apply, hreal]
      | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]

end Langlands.RealReductive.Bridge
