import Langlands.Stabilization.Local.SeparatingTests
import Langlands.Stabilization.Local.KeySum

/-! # Finite-place implications of the globalization argument in MW X.7.7 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Local.FiniteKeys

open Langlands.Global GroupScheme Endoscopy.SimultaneousTransfer Langlands.Stabilization.Spectral
open AdelicInduction Weighted PadicKey FiniteEpsilon FiniteEpsilon.Family SeparatingTests
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
  twistedPointTotallyDisconnected

/-- Comparison of auxiliary representatives with the actual scalar of the
central translation or the normalized transition. -/
inductive Change {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {M : SourceSpace k} {Y : StableSpace k}
    (A : LocalMatching M Y) (p : A.N.rows Y.E) :
    {Z : StableSpace k} → (B : LocalMatching M Z) → B.N.rows Z.E → ℂˣ → Prop where
  | same : Change A p A p 1
  | shift (r : A.N.rows Y.E) (c : rationalPoints Y.E.C.toGrp)
      (h : geometricConjugate Y.φ (Y.E.includeCenter c * p.val.val) r.val.val) :
      Change A p A r (Y.S.χ c)⁻¹
  | transition {Z : StableSpace k} (B : LocalMatching M Z) (r : B.N.rows Z.E)
      (T : Transition Y.S Z.S) (I : ChartIso Y.θ Z.θ)
      (hn : Transition.Normalization A.A B.A T I) (hp : I.paired Y.E Z.E p.val r.val) :
      Change A p B r (T.weight p.val.val r.val.val)

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
  {D : AdelicTwist F G} {E : AdelicTwist F M}
  {R : ProperLeviMap D E} {V : Finset (FinitePlace F)} {S : Family R V}

/-- Empty rational fibres need no global test. At other points the
expansion and the auxiliary places can depend on the input. -/
def verified (S : Family R V) (i : ↥V) (e : (S.C i).E.Idx) :
    Set (((S.C i).E.levi e).pair.N.rows ((S.C i).E.levi e).Y.E) :=
  {p | ((S.C i).E.levi e).pair.N.locus ((S.C i).E.levi e).Y.E p.val = ∅ ∨
    ∀ g : S.allowed i, ∃ (T : Expansion S) (x : T.J) (K : ↥V → Set S.Point),
      Isolates T x i g K ∧ ∃ h : (T.row x).e i = e, h ▸ (T.row x).p i = p}

def Coverage (S : Family R V) : Prop :=
  ∀ i, LocalCondition (S.C i) (S.B i).index (Twisted.exceptional (S.A i).t (S.B i).P.value)
    S.laws ∧ ∀ e, Dense (verified S i e)

def Canonical (s : S.Multipliers) : Prop :=
  Key s ∧ ∀ i, Normalized (S.C i) (S.B i).index
    (Twisted.exceptional (S.A i).t (S.B i).P.value) S.laws (s i)

/-- At each selected class the normalizing scalars multiply to one
over the entire level. -/
def Consistent (P : KeySum.SumData S) (x j : P.J) : Prop :=
  ∃ (a : ↥V → ℂˣ) (b : InfinitePlace F → ℂˣ),
    (∀ i, Change ((S.C i).E.levi ((P.row x).e i)).pair ((P.row x).p i)
      ((S.C i).E.levi ((P.row j).e i)).pair ((P.row j).p i) (a i)) ∧
    (∀ v, (P.U j).ordinary v = (b v : ℂ) * (P.U x).ordinary v ∧
      (P.U j).changed v = (b v : ℂ) * (P.U x).changed v) ∧
    (∏ i, (a i : ℂ)) * (∏ v, (b v : ℂ)) = 1

/-- Input for the second isolation, before selecting any finite tests. -/
structure Selection (P : KeySum.SumData S) (T : Finset P.J) (x : P.J)
    (K : ↥V → Set S.Point) : Prop where
  subset : T ⊆ P.terms
  chosen : x ∈ T
  unramified : (P.B x).Unramified
  positive : 0 < P.weight x
  good : ∀ j ∈ T, (P.B j).Restricted ∧ 0 ≤ P.weight j
  nonzero : ∀ v, (P.U x).ordinary v ≠ 0
  compatible : ∀ j ∈ T, Consistent P x j
  sites : Sites (P.row x) ∅ K
  excluded : ∀ j ∈ P.terms, j ∉ T → ∃ i, P.row j ∈ K i

/-- Finite key hypothesis 1 and cancellation with the infinite orbital
ratios, from two isolation arguments and their explicit local inputs. -/
def Statement : Prop :=
  SeparatingTests.Statement → BlockTest.Statement.{0} → Prescribe.{0} →
  SharpConstant.Statement → SharpProjectionStatement.{0,0} →
  IsolationStatement → FiniteEpsilon.Statement → AlmostAuxiliaryRestriction.{0} →
  DenseCriterion.{0} → KeySum.Statement → AuxiliaryCovariance.{0} → PadicKey.Covariance.{0} →
  OutsideUnits.Statement → UnitMass.Statement.{0} → SourceStabilityLaws.{0} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    {D : AdelicTwist F G} {E : AdelicTwist F M}
    {R : ProperLeviMap D E} {V : Finset (FinitePlace F)} (S : Family R V), Coverage S →
    (∃! s : S.Multipliers, Canonical s) ∧
    ∀ (P : KeySum.SumData S) (T : Finset P.J) (x : P.J) (K : ↥V → Set S.Point),
      Selection P T x K →
      (∃ f : S.Test, Values (P.row x) ∅ K f ∧ P.Isolated f T x) ∧
      ((∀ f : S.Test, Values (P.row x) ∅ K f → P.expansion.sum f = 0) →
        ∀ s : S.Multipliers, Key s → P.balance s x = 0)

end Langlands.Stabilization.Local.FiniteKeys
