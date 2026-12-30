import Langlands.Stabilization.Local.SinglePlace
import Langlands.Stabilization.Local.MixedDescent

/-! # From geometric splitting to the mixed epsilon tensor in MW X.7.2 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical TensorProduct

namespace Langlands.Stabilization.Local.MixedSplitting

open MixedDescent

open Langlands.Global GroupScheme Endoscopy.SimultaneousTransfer Langlands.Stabilization.Spectral
open Weighted PadicKey FiniteEpsilon FiniteEpsilon.Family Langlands.Stabilization.Local.Archimedean WeightedReal
open scoped Endoscopy.SimultaneousTransfer.PointInstances AdelicInduction
attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
  twistedPointTotallyDisconnected

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
  {D : AdelicTwist F G} {E : AdelicTwist F M}
  {R : ProperLeviMap D E} {V : Finset (FinitePlace F)} {S : Family R V}

/-- Results used to evaluate the regular terms at the selected Levi. -/
structure Inputs : Prop where
  single : SinglePlace.Statement
  mixed : MixedDescent.Statement
  fin : FiniteDescent.Statement
  real : RealInsertion.Statement
  geometric : RealGeometricComparisonStatement.{0,0,0,0,0,0,0,0,0,0}
  integral : RealIntegralLinkStatement
  regroup : LinkExpansion.RegroupStatement.{0,0,0,0,0}
  quotient : RealInvariantQuotientStatement

/-- One pair of splitting expansions at a proper Levi. -/
structure Expansion (V : Finset (FinitePlace F)) where
  P : SinglePlace.System (↥V ⊕ InfinitePlace F)
  compatible : P.Compatible
  r : P.Rows
  s : P.Rows
  proper : ∀ v l, l ≠ ⊤ → r v l = s v l

namespace Expansion
variable {A : Infinity E} (T : Expansion V)

def invariant : ℂ := T.P.expansion T.r

def endoscopic : ℂ := T.P.expansion T.s

def finitePlaces : Finset ↥V := Finset.univ.filter fun i => T.P.Active (.inl i)

def infinitePlaces : Finset (InfinitePlace F) := Finset.univ.filter fun v => T.P.Active (.inr v)

/-- Local identifications for the selected Levi at a rational regular point.
The last two clauses are local comparison away from the active places. -/
structure Selected (f : S.Test) (g : A.Test) (c : MixedDescent.Class S A) : Prop where
  finOrd : ∀ i, T.r (.inl i) ⊥ = c.fin.row.ordinary f i
  finInv : ∀ i, T.r (.inl i) ⊤ =
    (S.C i).invariant.integral ((S.A i).levi.X.tests.eval (c.fin.p i).val) (f i).val
  finEndo : ∀ i, T.s (.inl i) ⊤ =
    (S.C i).E.integral (S.C i).stable ((S.A i).levi.X.tests.eval (c.fin.p i).val) (f i).val
  archOrd : ∀ v, T.r (.inr v) ⊥ = c.ordinary g v
  archInv : ∀ v, T.r (.inr v) ⊤ = (A.B v).S.ordinary ((A.Y v).point (c.p v)) (g v)
  archEndo : ∀ v, T.s (.inr v) ⊤ = (A.B v).endoscopic (c.d v) (g v)
  finAway : ∀ i ∉ T.finitePlaces, Agrees (S.C i) (f i).val
  archAway : ∀ v ∉ T.infinitePlaces, c.difference g v = 0

/-- Larger Levi spaces satisfy top comparison. For a Levi missing the selected
one at two cuspidal places only the ordinary finite rows are needed. -/
def Removed (S : Family R V) (f : S.Test) : Prop :=
  (∀ v, T.r v ⊤ = T.s v ⊤) ∨
  ∃ (d : FiniteDescent.Row S) (i j : ↥V),
    i ≠ j ∧ CuspidalAt S f i ∧ CuspidalAt S f j ∧ d.misses i ∧ d.misses j ∧
    (∀ k, T.r (.inl k) ⊥ = d.ordinary f k)

end Expansion

/-- Regular comparison for a proper Levi before summing over rational classes. -/
def Statement : Prop :=
  Inputs → ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    {D : AdelicTwist F G} {E : AdelicTwist F M}
    {R : ProperLeviMap D E} {V : Finset (FinitePlace F)} (S : Family R V) (A : Infinity E),
    FiniteDescent.Realized S → A.Links → (∃! ev, A.Evaluates ev) ∧
    ∀ ev, A.Evaluates ev → ∀ (f : S.Test), Applicable S f → ∀ (g : A.Test) (T : Expansion V),
      (T.Removed S f → T.invariant = T.endoscopic) ∧
      ∀ c : MixedDescent.Class S A, T.Selected f g c →
        T.invariant - T.endoscopic = -c.orbital ev (A.h (S := S) f g)

#check Expansion.Selected
#check Statement

end Langlands.Stabilization.Local.MixedSplitting
