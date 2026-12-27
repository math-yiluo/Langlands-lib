import Langlands.Endoscopy.CoTempered.PacketStage
import Langlands.Endoscopy.Classification.MultiplicativeActionProof
import Langlands.Endoscopy.Classification.ResidualDeterminant
import Langlands.Representation.Twist.Definitions

/-! # Determinant support for mixed induction with repeated labels -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedAllDeterminant
open Langlands.Endoscopy.Classification Packet PacketCoordinates
open scoped Classical
universe t v k i g r o a

/-- The twist on induced classes above the residual determinant partners.
Only the good reflections are tested on these equivalences. -/
def Reflection {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {D : B.Transfers.{t,v,k,i,g,r,o,a}}
    (R : D.Operators) {x : Key K} (p : B.Presentation x)
    (τ : B.S.DetTwist (B.P p.residual).group) : Prop :=
  ∃ χ : (B.group x).X →* ℂˣ,
    (∀ z, (χ z : ℂ) = if z ∈ (B.group x).identity then 1 else -1) ∧
    ∀ c d : p.Class, d.val = τ.twist c.val →
      ∃ E : (twist χ (R.ind p c)).Equiv (R.ind p d),
        ∀ j (h : B.C.goodType (B.P x).group (p.gl j)) u,
          R.pairedOp p d (p.reflGen j) (E u) =
            parityCharacter ((B.P x).family.det (e (p.places (.inr (⟨j,h⟩,false))))) •
              E (R.pairedOp p c (p.reflGen j) u)

/-- Derive opposite-component vanishing from the residual occurrence action,
its scalar extensions and covariance on good reflections. -/
def AllDeterminantStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {D : B.Transfers.{t,v,k,i,g,r,o,a}}
    (R : D.Operators) {x : Key K} (p : B.Presentation x),
    (∀ b, B.C.dim (B.C.dualConj b) = B.C.dim b) →
    R.ALIR x → Normalized R p → ResidualScalars R p →
    (B.C.kind (B.P x).group = .evenO →
      ∃ τ : B.S.DetTwist (B.P p.residual).group,
        Nonempty (B.Action p.residual τ) ∧ Reflection R p τ) →
    B.DetSupport x

#check Reflection
#check AllDeterminantStatement
end Langlands.Endoscopy.CoTempered.MixedAllDeterminant
