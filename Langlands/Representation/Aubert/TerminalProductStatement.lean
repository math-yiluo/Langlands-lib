import Langlands.Representation.Aubert.CutTerminalEffectivity
import Langlands.Representation.Aubert.GradedGrothendieck
import Langlands.Representation.CuspidalSupport.LeviDefinitions

/-! # Opposite induction on ordinary GL terminal quotients -/

namespace Langlands.Aubert.ActualCutComplex
open GeneralLinear SmoothRep CuspidalSupport
universe u v

/-- The positive-rank binary case of AGIKMS Theorem B.2.3(5) in the
matrix cut model. Each factor is supported on one quasicuspidal Levi shape.
The opposite induction is written with the two factors reversed. -/
def TerminalProductStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (E : PadicField.{u} p) (D : E.TopologicalData),
  letI := D.topology
  ∀ (a b : ℕ), 0 < a → 0 < b →
  ∀ (A : SmoothRep.{0,u,max u v} ℂ (GeneralLinear a E.Carrier))
    (B : SmoothRep.{0,u,max u v} ℂ (GeneralLinear b E.Carrier))
    (hA : A.HasFiniteLength) (hB : B.HasFiniteLength)
    (S : BlockShape a) (T : BlockShape b)
    (σ : SmoothRep.{0,u,max u v} ℂ (S.Levi E.Carrier))
    (τ : SmoothRep.{0,u,max u v} ℂ (T.Levi E.Carrier)),
    σ.HasFiniteLength → IsLeviQuasicuspidal S σ.representation →
    IsSubquotient A ((D.normalizedParabolicInductionFunctor S).obj σ) →
    τ.HasFiniteLength → IsLeviQuasicuspidal T τ.representation →
    IsSubquotient B ((D.normalizedParabolicInductionFunctor T).obj τ) →
    let i := S.length - 1
    let j := T.length - 1
    let X := (terminalObject.{u,v} E D A hA i).val
    let Y := (terminalObject.{u,v} E D B hB j).val
    let AB := (D.binaryNormalizedProductFunctor a b).obj (A,B)
    let hAB := binaryProduct_preservesFiniteLength.{u,v} E D a b A B hA hB
    let YX := (D.binaryNormalizedProductFunctor b a).obj (Y,X)
    Nonempty ((terminalObject.{u,v} E D AB hAB (i+j+1)).val.representation.Equiv
      ((Derivative.generalLinearRankCast D (Nat.add_comm b a)).obj YX).representation)

end Langlands.Aubert.ActualCutComplex
