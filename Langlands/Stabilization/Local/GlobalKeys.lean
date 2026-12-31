import Langlands.Stabilization.Local.GeometricVanishing
import Langlands.Stabilization.Local.TransferredRows
import Langlands.Stabilization.Local.FiniteKeys

/-! # The two finite-place isolations from global comparisons in X.7.7 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4500
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Local.GlobalKeys

open Langlands.Global GroupScheme Endoscopy.SimultaneousTransfer Langlands.Stabilization.Spectral
open AdelicInduction Weighted PadicKey FiniteEpsilon FiniteEpsilon.Family SeparatingTests
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
  twistedPointTotallyDisconnected

universe v w v' w' u

structure Inputs : Prop where
  geometric : GeometricVanishing.Statement.{v,w,v',w',u}
  data : GeometricVanishing.Inputs.{v,w,v',w',u}
  transfers : TransferredRows.Statement
  keys : FiniteKeys.Statement
  separation : SeparatingTests.Statement
  blocks : BlockTest.Statement.{0}
  prescribe : Prescribe.{0}
  sharp : SharpConstant.Statement
  projection : SharpProjectionStatement.{0,0}
  isolation : IsolationStatement
  tensor : FiniteEpsilon.Statement
  restriction : AlmostAuxiliaryRestriction.{0}
  density : DenseCriterion.{0}
  cancellation : KeySum.Statement
  auxiliary : AuxiliaryCovariance.{0}
  covariance : PadicKey.Covariance.{0}
  outside : OutsideUnits.Statement
  unit : UnitMass.Statement.{0}

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
  [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
  {D : AdelicTwist F G} {E : AdelicTwist F M}
  {R : ProperLeviMap D E} {V : Finset (FinitePlace F)} {S : Family R V}

/-- Record both transfers at every index of the expansion before weighting. -/
def values (T : Expansion S) (f : S.Test) : ↥T.terms → ℂ × ℂ :=
  fun j => (transfer (T.row j) (S.total (PiTensorProduct.tprod ℂ f)),
    transfer (T.row j) (S.constants (PiTensorProduct.tprod ℂ f)))

def Presented (T : Expansion S) (f : S.Test) : Prop :=
  ∃ (Y : GeometricVanishing.Presentation.{v,w,v',w',u} S f)
    (P : TransferredRows.Coordinates S Y.A Y.Q.main T),
    P.Matches Y.g ∧ P.test (Y.A.h (S := S) f Y.g) = Y.t

/-- One simultaneous linear combination for all rows and both transfers. -/
def Spanned (T : Expansion S) (f : S.Test) : Prop :=
  values T f ∈ Submodule.span ℂ (values T '' {g | Presented.{v,w,v',w',u} T g})

def rows (S : Family R V) (i : ↥V) (e : (S.C i).E.Idx) :
    Set (((S.C i).E.levi e).pair.N.rows ((S.C i).E.levi e).Y.E) :=
  {p | ((S.C i).E.levi e).pair.N.locus ((S.C i).E.levi e).Y.E p.val = ∅ ∨
    ∀ g : S.allowed i, ∃ (T : Expansion S) (x : T.J) (K : ↥V → Set S.Point),
      x ∈ T.terms ∧ T.a x ≠ 0 ∧ Sites (T.row x) {i} K ∧
      (∀ y ∈ T.terms, y ≠ x → ∃ m n, m ≠ n ∧ m ≠ i ∧ n ≠ i ∧
        T.row y ∈ K m ∧ T.row y ∈ K n) ∧
      (∀ f : S.Test, f i = g → Values (T.row x) {i} K f → Spanned.{v,w,v',w',u} T f) ∧
      ∃ h : (T.row x).e i = e, h ▸ (T.row x).p i = p}

def Coverage (S : Family R V) : Prop :=
  ∀ i, LocalCondition (S.C i) (S.B i).index (Twisted.exceptional (S.A i).t (S.B i).P.value)
    S.laws ∧ ∀ e, Dense (rows.{v,w,v',w',u} S i e)

def Statement : Prop :=
  Inputs.{v,w,v',w',u} → ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    {D : AdelicTwist F G} {E : AdelicTwist F M}
    {R : ProperLeviMap D E} {V : Finset (FinitePlace F)} (S : Family R V),
    (∀ (T : Expansion S) (f : S.Test), Spanned.{v,w,v',w',u} T f → T.sum f = 0) ∧
    (Coverage.{v,w,v',w',u} S →
      (∃! s : S.Multipliers, FiniteKeys.Canonical s) ∧
      ∀ (P : KeySum.SumData S) (T : Finset P.J) (x : P.J) (K : ↥V → Set S.Point),
        FiniteKeys.Selection P T x K →
        (∀ f : S.Test, Values (P.row x) ∅ K f → Spanned.{v,w,v',w',u} P.expansion f) →
        (∃ f : S.Test, Values (P.row x) ∅ K f ∧ P.Isolated f T x ∧ P.expansion.sum f = 0) ∧
        ∀ s : S.Multipliers, Key s → P.balance s x = 0)

#check Presented
#check Spanned
#check Statement

end Langlands.Stabilization.Local.GlobalKeys
