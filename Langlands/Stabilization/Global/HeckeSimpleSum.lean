import Langlands.Endoscopy.GlobalPacket.Exhaustion.OmittedSites
import Langlands.Endoscopy.Classification.LateSimpleIsolation

/-! # The simple part of the comparison on a common family -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6200
set_option maxHeartbeats 3000000
open scoped Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Endoscopy.Classification
open Langlands.Endoscopy.GlobalPacket.Exhaustion

namespace Langlands.Stabilization.Global
open HeckeSpectrum
universe k v w b

/-- Test the shorter family identity by the omitted simple sum. At an elliptic
parameter the discrepancy is computed from a twisted evaluation and the
retained value. The prediction need not agree with the retained value. -/
def HeckeSimpleSumStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
    [Algebra F E] {C : CuspidalData.{k}} {n : ℕ} {X : HeckeStage F}
    {Φ : HeckeParameter X E C n} {Idx : Type} {W : Type} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {B : HeckeSystem X Idx}
    {C' : ℝ → B.Classes} (J : B.SimpleFamily Φ C' L a) (ψ : LinearParameters C n)
    (D : Set Idx) (U : ℝ → X.U.ClassParts X.D), D ⊆ J.simple →
    B.FamilyIdentity J.datum J.ell J.σ id (U (Φ.t ψ)) (C' (Φ.t ψ)) →
    let y := B.representatives J.datum J.ell J.σ
    let V := fun (Y : J.system.Fam) (j : J.simple) =>
      B.contribution Φ id C' ψ j.val (y Y j.val)
    let omitted := fun (Y : J.system.Fam) (j : J.simple) =>
      if j.val ∈ D then B.iota j.val * V Y j else 0
    let shorter := RemainingForms J ψ D (U (Φ.t ψ))
    (shorter ↔ ∀ Y, HasSum (omitted Y) 0) ∧
    (∀ (T : J.Determinants) (η : HeckeCharacter F), Φ.HasDeterminant ψ η →
      (∀ j : J.simple, j.val ∈ D → T.η j ≠ η) → shorter) ∧
    (LateSimpleIsolationStatement.{k,v,w,b,0,0} →
      ∀ R : HeckeRanks F E C, R.Below n → Φ.Separates → Function.Injective Φ.c →
        Elliptic C ψ.val.val → B.Specializes Φ id U C' → ∀ i : J.simple,
        (∀ j : J.simple, j.val ∉ D → j ≠ i → ∀ Y, V Y j = 0) →
        let eval := fun (Y : J.system.Fam) (f : X.D.space) (p : Idx → ℂ) =>
          J.system.Matches f Y.val ∧
          Late.TwistedEvaluation.{k,v,w,b,0,0} Φ R ψ B U C' J i f (y Y) p
        let main := fun Y => if i.val ∈ D then 0 else V Y i
        (∀ Y f p, eval Y f p → HasSum (omitted Y) (B.iota i.val * (p i.val - main Y))) ∧
        ((∀ Y, ∃ f p, eval Y f p ∧ p i.val = main Y) → shorter) ∧
        ((∀ Y, ∃ f p, eval Y f p) →
          (shorter ↔ ∀ Y f p, eval Y f p → p i.val = main Y)))

end Langlands.Stabilization.Global
