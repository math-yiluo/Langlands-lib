import Langlands.Stabilization.Descent.ParticularForward
import Langlands.Stabilization.Descent.DescentMaximalFibre
import Langlands.Stabilization.Descent.DescentDualDatum

/-! # A common maximal triple for all choices of section and comparison -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.Stabilization.Descent

open Langlands.Global StableParameters DescentRefinement DescentMaximalFibre
open ParticularLift ParticularProjection ParticularForward DescentDualDatum

universe u v w r

namespace DescentDistinguishedLift

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {E : Expansion.{u} F V} (K : E.Torus) (p : Pair E.C)
  (M : ParticularDual.Maximal (E.S.input E.i).X)
  (A : Framed (E.S.input E.i).X E.C) (N : A.frame.T.MatrixTwist (E.S.input E.i).X.L.n)

/-- The family membership and lift conclusions used from the forward calculation. -/
def Forward : Prop :=
  (∃ j, (E.family.datum j).Equivalent M.D) ∧
    ∀ j x, (E.family.datum j).IsEquivalence M.D x → Lifted.{u,v,w,r} K p A N j x

/-- Profile indices in the distinguished class occur precisely at the unit label.
The equivalence is asserted separately for each available profile. -/
def Profiles (C : DescentComparison.Data.{u,v,w,r} K p) (B : Labels C A.frame.T) : Prop :=
  ∀ h (x : C.Y.Profiles h), (B.label h).s = 1 ↔
    ∃! i : (C.Y.row h x).J, Over K p M.D ((C.rows h x).symm i).val

/-- One triple works before choosing the family equivalence, section or test. -/
structure Common (z : K.Triple p) : Prop where
  member : Over K p M.D z
  lift : Raw K p z.1 z.2.val
  count : Count K p M.D z
  projected : ∀ C : DescentComparison.Data.{u,v,w,r} K p, Projected K p M.D z C
  choices : ∀ j x, (E.family.datum j).IsEquivalence M.D x →
    Represents (E.family.datum j) N 1 1 x ∧
    ∃ a : Position E N j, a.x = x ∧ a.s = 1 ∧
      ∀ b : E.Index → K.T, (∀ i, K.q (b i) = i) →
        z.1 = b (.inl j) ∧ K.q z.1 = .inl j ∧
        ∀ (C : DescentComparison.Data.{u,v,w,r} K p) (B : Labels C A.frame.T) rest,
          B.Reads (a.mark K b rest) → Projects (A := A) z C B ∧ Profiles K p M A C B

end DescentDistinguishedLift

/-- Passing from the forward maximal lift to the single index removed in VII.9.7. -/
def DescentDistinguishedLiftStatement : Prop :=
  ChamberParametersStatement → ChamberFibreStatement → DescentMaximalFibreStatement.{u,v,w,r} →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {E : Expansion.{u} F V} (K : E.Torus) (p : Pair E.C)
    (M : ParticularDual.Maximal (E.S.input E.i).X)
    (A : Framed (E.S.input E.i).X E.C) (N : A.frame.T.MatrixTwist (E.S.input E.i).X.L.n),
    DescentDistinguishedLift.Forward.{u,v,w,r} K p M A N →
    ∃! z : K.Triple p, DescentDistinguishedLift.Common.{u,v,w,r} K p M A N z

end Langlands.Stabilization.Descent
