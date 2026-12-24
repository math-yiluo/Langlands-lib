import Langlands.Stabilization.Local.PadicKey

/-! # Dense proportionality and descent of the local multiplier in MW X.7.7 -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.PadicKey
open GroupScheme Endoscopy.SimultaneousTransfer Weighted Epsilon
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {G M : SourceSpace F} {Y : StableSpace F}
  {t : LocalTriplet G} {L : SourceLevi G M} (C : ComparisonInputs t L)
  {Z : Type w} [TopologicalSpace Z] (q : G.tests.Index → Z) (X : Set Z)
  (laws : DescentLaws.{0})

/-- The second form in X.7.7 (3), on the very same tests as the first. -/
def constantRow (L : SourceLevi G M) (A : LocalMatching M Y) (p : A.N.rows Y.E) :
    tests00 G.tests q X →ₗ[ℂ] ℂ :=
  (auxiliaryValue A p).comp ((L.constant laws).comp (tests00 G.tests q X).subtype)

/-- Points at which the implication of X.7.7 (3) holds for every allowed test. -/
def kernelLocus (A : LocalMatching M Y) : Set (A.N.rows Y.E) :=
  {p | LinearMap.ker (constantRow q X laws L A p) ≤ LinearMap.ker (epsilonRow C q X A p)}

/-- At every point a test detects the constant term or the epsilon forms vanish
on a neighborhood. The second alternative includes rows locally without matches. -/
def LocalCondition : Prop := ∀ e (p : (C.E.levi e).pair.N.rows (C.E.levi e).Y.E),
  constantRow q X laws L (C.E.levi e).pair p ≠ 0 ∨
    ∀ᶠ r in 𝓝 p, epsilonRow C q X (C.E.levi e).pair r = 0

/-- Fix the otherwise undetermined value at points where the constant term
vanishes for every allowed test. -/
def Normalized (s : Factors C) : Prop := ∀ e (p : (C.E.levi e).pair.N.rows (C.E.levi e).Y.E),
  constantRow q X laws L (C.E.levi e).pair p = 0 → s e (downstairs (C.E.levi e).pair p) = 0

/-- The kernel condition is closed, independently of the local condition.
The projection from the auxiliary rows onto their downstairs image is open. -/
def RowTopology : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G M : SourceSpace F}
    {t : LocalTriplet G} {L : SourceLevi G M} (C : ComparisonInputs t L)
    {Z : Type w} [TopologicalSpace Z] (q : G.tests.Index → Z) (X : Set Z)
    (laws : DescentLaws.{0}) (e : LocalWeightedDatum M (WeilAt F)),
    IsOpenMap (downstairs e.pair) ∧ IsClosed (kernelLocus C q X laws e.pair)

/-- Dense verification of X.7.7 (3) recovers a unique normalized, locally
constant multiplier downstairs under the stated local condition. -/
def DenseCriterion : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G M : SourceSpace F}
    {t : LocalTriplet G} {L : SourceLevi G M} (C : ComparisonInputs t L)
    {Z : Type w} [TopologicalSpace Z] (q : G.tests.Index → Z) (X : Set Z)
    (laws : DescentLaws.{0}), LocalCondition C q X laws →
    (KeyOne C q X laws ↔ ∀ e, Dense (kernelLocus C q X laws (C.E.levi e).pair)) ∧
    (KeyOne C q X laws → ∃! s : Factors C, Multiplies C q X laws s ∧ Normalized C q X laws s) ∧
    ∀ s : Factors C, Multiplies C q X laws s → Normalized C q X laws s →
      ∀ e (p r : (C.E.levi e).pair.N.rows (C.E.levi e).Y.E)
        (c : rationalPoints (C.E.levi e).Y.E.C.toGrp),
      geometricConjugate (C.E.levi e).Y.φ ((C.E.levi e).Y.E.includeCenter c * p.val.val) r.val.val →
      s e (downstairs (C.E.levi e).pair p) = s e (downstairs (C.E.levi e).pair r)

def DensityStatement : Prop := RowTopology.{w} ∧ DenseCriterion.{w}

end Langlands.Stabilization.Local.PadicKey
