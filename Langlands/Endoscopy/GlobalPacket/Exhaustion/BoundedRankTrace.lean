import Langlands.Analysis.OperatorTraceFiniteCompression
import Langlands.Stabilization.Global.HeckeDiscrete
import Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedTrace

/-! # The selected discrete trace on tests of bounded operator rank -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The image may vary with the operator. Only its dimension enters the estimate. -/
theorem trace_bound_of_image (T : H →L[ℂ] H) (U : Submodule ℂ H) [FiniteDimensional ℂ U]
    (h : ∀ x, T x ∈ U) :
    ‖operatorTrace T‖ ≤ (Module.finrank ℂ U : ℝ) * ‖T‖ := by
  let p : H →L[ℂ] U := T.codRestrict U h
  have eq : T = U.subtypeL.comp p := by ext x; rfl
  let b := stdOrthonormalBasis ℂ U
  calc
    ‖operatorTrace T‖ = ‖∑ i, ⟪b i, (p.comp U.subtypeL) (b i)⟫_ℂ‖ := by
      rw [eq,(operatorTrace_finite_compression U.subtypeL p).2,operatorTrace_eq_sum_diagonal b]
    _ ≤ ∑ _i : Fin (Module.finrank ℂ U), ‖T‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (norm_inner_le_norm _ _).trans ?_
      rw [b.norm_eq_one,one_mul]
      change ‖T (b i : H)‖ ≤ ‖T‖
      refine (T.le_opNorm (b i : H)).trans ?_
      change ‖T‖ * ‖b i‖ ≤ ‖T‖
      rw [b.norm_eq_one,mul_one]
    _ = _ := by simp

variable {A : Type*} [SeminormedAddCommGroup A] [NormedSpace ℂ A]
  (T : A →L[ℂ] H →L[ℂ] H) (U : Submodule ℂ H) [FiniteDimensional ℂ U]
  (h : ∀ a x, T a x ∈ U)

/-- A family of operators taking values in a common finite-dimensional
subspace has a continuous trace functional. -/
def traceOnImage : A →L[ℂ] ℂ := by
  have tc : ∀ a, IsTraceClass (T a) := by
    intro a
    let p := (T a).codRestrict U (h a)
    have eq : T a = U.subtypeL.comp p := by ext x; rfl
    rw [eq]
    exact (operatorTrace_finite_compression U.subtypeL p).1
  let L : A →ₗ[ℂ] ℂ := {
    toFun := fun a => operatorTrace (T a)
    map_add' := fun a b => by rw [map_add, operatorTrace_add _ _ (tc a) (tc b)]
    map_smul' := fun c a => by rw [map_smul, operatorTrace_smul _ _ (tc a)]; rfl }
  refine L.mkContinuous ((Module.finrank ℂ U : ℝ) * ‖T‖) fun a => ?_
  rw [mul_assoc]
  exact (trace_bound_of_image _ U (h a)).trans
    (mul_le_mul_of_nonneg_left (T.le_opNorm a) (Nat.cast_nonneg _))

@[simp] theorem traceOnImage_apply (a : A) :
    traceOnImage T U h a = operatorTrace (T a) := rfl
end

namespace Selected
universe r a
variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  (D : HeckeDiscrete X) {Q : Type r} (q : ↥(X.U.CA X.D) → Q) (t : ℝ) (c : Q)

local notation "dg" => (Measure.haar : Measure (AdelicGroupPoints F X.G))

/-- Compression of the canonical integrated operator is contractive for the
adelic L¹ norm. -/
theorem norm_operator (f : X.D.space) :
    ‖D.operator q t c f‖ ≤ ∫ g, ‖f.val g‖ ∂dg := by
  let ρ := canonicalL2RightAction F X.G centralSplitTorusCharacter.{0} D.reductive
  have hρ := norm_canonicalL2RightAction D.reductive
  let W := SelectedTrace.space (D.parts q t c)
  apply ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ => norm_nonneg _)
  intro x
  rw [HeckeDiscrete.operator,← CanonicalSelectedTrace.action_eq]
  refine (W.norm_orthogonalProjectionOnto_apply_le _).trans ?_
  exact integratedIsometricActionLinear_bound dg (boundedAction ρ hρ) hρ
    (CanonicalSelectedTrace.orbit D.reductive) f.val (D.test f) x.val

variable {A : Type a} [SeminormedAddCommGroup A] [NormedSpace ℂ A]

/-- A test family at fixed level and coefficient bound. The scalar L¹
estimate and dimension bound are uniform over the family. -/
structure RankBound (test : A →ₗ[ℂ] X.D.space) where
  n : ℕ
  C : ℝ
  volume : ∀ a, (∫ g, ‖(test a).val g‖ ∂dg) ≤ C * ‖a‖
  image : ∀ a, ∃ U : Submodule ℂ (SelectedTrace.space (D.parts q t c)),
    FiniteDimensional ℂ U ∧ Module.finrank ℂ U ≤ n ∧ ∀ x, D.operator q t c (test a) x ∈ U

variable {D q t c} {test : A →ₗ[ℂ] X.D.space} {R : X.D.space →ₗ[ℂ] ℂ}

/-- Restrict the selected trace to a bounded rank family. -/
def RankBound.trace (B : RankBound D q t c test) (hR : D.IsTrace q t c R) : A →L[ℂ] ℂ :=
  (R.comp test).mkContinuous ((B.n : ℝ) * B.C) (by
    intro a
    obtain ⟨U,hU,hn,hu⟩ := B.image a
    rw [LinearMap.comp_apply,(hR _).2,mul_assoc]
    apply (trace_bound_of_image _ U hu).trans
    exact mul_le_mul (Nat.cast_le.mpr hn) ((norm_operator D q t c _).trans (B.volume a))
      (norm_nonneg _) (Nat.cast_nonneg _))

@[simp] theorem RankBound.trace_apply (B : RankBound D q t c test) (hR : D.IsTrace q t c R) (a : A) :
    B.trace hR a = R (test a) := rfl

end Selected
end Langlands.Endoscopy.GlobalPacket.Exhaustion
