import Langlands.Stabilization.Local.FiniteIsolation
import Langlands.Stabilization.Local.OutsideUnits
import Langlands.Stabilization.Spectral.AdelicStability

/-! # Cancellation of the isolated stable class sum in MW X.7.7 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical TensorProduct

namespace Langlands.Stabilization.Local.KeySum

open Langlands.Global GroupScheme Endoscopy.SimultaneousTransfer Langlands.Stabilization.Spectral
open AdelicInduction Weighted PadicKey FiniteEpsilon FiniteEpsilon.Family
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
  twistedPointTotallyDisconnected
attribute [local instance high] Endoscopy.TwistedSpace.quotientMeasurableSpace
attribute [local instance] Endoscopy.TwistedSpace.quotientBorelSpace

/-- Comparison of auxiliary representatives at a place. Both central
translation within a stable class and normalized change of data are allowed. -/
inductive Related {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {M : SourceSpace k} {Y : StableSpace k}
    (A : LocalMatching M Y) (p : A.N.rows Y.E) :
    {Z : StableSpace k} → (B : LocalMatching M Z) → B.N.rows Z.E → Prop where
  | same : Related A p A p
  | shift (r : A.N.rows Y.E) (c : rationalPoints Y.E.C.toGrp)
      (h : geometricConjugate Y.φ (Y.E.includeCenter c * p.val.val) r.val.val) :
      Related A p A r
  | change {Z : StableSpace k} (B : LocalMatching M Z) (r : B.N.rows Z.E)
      (T : Transition Y.S Z.S) (I : ChartIso Y.θ Z.θ)
      (hn : Transition.Normalization A.A B.A T I) (hp : I.paired Y.E Z.E p.val r.val) :
      Related A p B r

variable {F : Type} [Field F] [NumberField F] {V : Finset (FinitePlace F)}

/-- Convergence of the individual archimedean integrals entering the stable row. -/
def Converges (B : OutsideUnits.Class V) (A : B.D.Stability) (v : InfinitePlace F)
    (h : PlaceGroupPoints F B.H (.inl v) → ℂ) : Prop :=
  Continuous h ∧ ∀ q : B.D.RegularPoint (.inl v),
    Integrable (weightedOrbit (Endoscopy.TwistedSpace.ofAut (B.D.placeTwist (.inl v)))
      (B.D.regularCoord (.inl v) q) le_rfl 1 h) (((A.measures (.inl v)).orbit q).ν)

/-- Two actual local functions per infinite place, before and after changing
the distinguished factor. Their realization by transfer is separate. -/
structure Infinite (B : OutsideUnits.Class V) where
  A : B.D.Stability
  p : ∀ v : InfinitePlace F, B.D.RegularPoint (.inl v)
  base : ∀ v, (p v).val = baseChangeBasePoint
    (GaloisPointComparison.baseMap F (Geometric.AtPlace F (.inl v))) B.H B.δ.val
  g : ∀ v : InfinitePlace F, PlaceGroupPoints F B.H (.inl v) → ℂ
  h : ∀ v : InfinitePlace F, PlaceGroupPoints F B.H (.inl v) → ℂ
  cg : ∀ v, Converges B A v (g v)
  ch : ∀ v, Converges B A v (h v)

namespace Infinite
variable {B : OutsideUnits.Class V} (U : Infinite B)

def ordinary (v : InfinitePlace F) : ℂ := U.A.orbital (.inl v) (U.p v) (U.g v)
def changed (v : InfinitePlace F) : ℂ := U.A.orbital (.inl v) (U.p v) (U.h v)
def ratio (v : InfinitePlace F) : ℂ := U.changed v / U.ordinary v
def product : ℂ := ∏ v, U.ordinary v
def total : ℂ := ∑ v, U.changed v * ∏ w ∈ Finset.univ.erase v, U.ordinary w

end Infinite

variable {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
  {D : AdelicTwist F G} {E : AdelicTwist F M}
  {R : ProperLeviMap D E} {S : Family R V}

/-- The finite downstairs point is the localization of the same rational
point as the infinite and outside factors, in a common twisted chart. -/
def Localizes (B : OutsideUnits.Class V) (d : S.Point) : Prop :=
  ∀ i : ↥V, let Y := ((S.C i).E.levi (d.e i)).Y
    let b := Spec.algebraMap F (FiniteCompletion F i.val)
    ∃ e : Y.H ≅ (GroupScheme.baseChange b).obj B.H,
      Y.θ.hom ≫ e.hom = e.hom ≫ (GroupScheme.baseChange b).map B.D.theta.asIso.hom ∧
      rationalPoints.map e.hom (Y.E.project (d.p i).val.val) =
        baseChangeBasePoint b B.H B.δ.val

structure SumData (S : Family R V) where
  J : Type
  terms : Finset J
  row : J → S.Point
  B : J → OutsideUnits.Class V
  U : ∀ j, Infinite (B j)
  weight : J → ℝ
  localizes : ∀ j ∈ terms, Localizes (B j) (row j)

namespace SumData
variable (P : SumData S)

/-- Separate the changes at finite places from those at infinite places. -/
def expansion : Expansion S where
  J := P.J
  terms := P.terms
  row := P.row
  a := fun j => (P.weight j : ℂ) * (P.B j).outside * (P.U j).product
  b := fun j => (P.weight j : ℂ) * (P.B j).outside * (P.U j).total

def constant (f : S.Test) (j : P.J) : ℂ :=
  (P.U j).product * ∏ i, c (P.row j) i (f i)

def balance (s : S.Multipliers) (x : P.J) : ℂ :=
  (∑ i, value (P.row x) s i) + ∑ v, (P.U x).ratio v

def coefficient (T : Finset P.J) : ℂ :=
  ∑ j ∈ T, (P.weight j : ℂ) * (P.B j).outside

/-- Conditions on the support and the common normalization after isolation.
Off the selected set, one finite zero suffices once key hypothesis 1 holds. -/
structure Isolated (f : S.Test) (T : Finset P.J) (x : P.J) : Prop where
  applicable : Applicable S f
  subset : T ⊆ P.terms
  chosen : x ∈ T
  unramified : (P.B x).Unramified
  positive : 0 < P.weight x
  good : ∀ j ∈ T, (P.B j).Restricted ∧ 0 ≤ P.weight j
  detected : P.constant f x ≠ 0
  common : ∀ j ∈ T, P.constant f j = P.constant f x
  finite : ∀ j ∈ T, ∀ i, Related ((S.C i).E.levi ((P.row x).e i)).pair ((P.row x).p i)
    ((S.C i).E.levi ((P.row j).e i)).pair ((P.row j).p i)
  infinite : ∀ j ∈ T, ∀ v,
    (P.U j).changed v * (P.U x).ordinary v = (P.U x).changed v * (P.U j).ordinary v
  excluded : ∀ j ∈ P.terms, j ∉ T → ∃ i, c (P.row j) i (f i) = 0

end SumData

/-- Transfer, factorization and cancellation following X.7.7 (1).
The infinite summands are ratios on the two specified functions. -/
def Statement : Prop :=
  FiniteEpsilon.Statement → AlmostAuxiliaryRestriction.{0} → PadicKey.Covariance.{0} →
  OutsideUnits.Statement → UnitMass.Statement.{0} → SourceStabilityLaws.{0} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    {D : AdelicTwist F G} {E : AdelicTwist F M}
    {R : ProperLeviMap D E} {V : Finset (FinitePlace F)} {S : Family R V}
    (P : SumData S) (s : S.Multipliers), Key s →
    ∀ (f : S.Test) (T : Finset P.J) (x : P.J), P.Isolated f T x →
      (∀ j ∈ T, (∀ i, value (P.row j) s i = value (P.row x) s i) ∧
        ∀ v, (P.U j).ratio v = (P.U x).ratio v) ∧
      P.coefficient T ≠ 0 ∧
      P.expansion.sum f = P.balance s x * P.constant f x * P.coefficient T ∧
      (P.expansion.sum f = 0 ↔ P.balance s x = 0)

end Langlands.Stabilization.Local.KeySum
