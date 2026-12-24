import Langlands.Stabilization.Local.AlmostAuxiliary
import Langlands.Stabilization.Local.EpsilonSchwartz
import Langlands.Stabilization.Local.Weighted.Statements

/-! # Key hypothesis 1 and the inversion step of MW X.3.5 at a finite place -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.PadicKey
open GroupScheme Endoscopy.SimultaneousTransfer Weighted Epsilon
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe v w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {G M : SourceSpace F} {Y : StableSpace F}
  {t : LocalTriplet G} {L : SourceLevi G M} (C : ComparisonInputs t L)
  {Z : Type w} [TopologicalSpace Z] (q : G.tests.Index → Z) (X : Set Z)

/-- Downstairs strongly regular points represented by auxiliary rows. -/
def baseRows (A : LocalMatching M Y) : Set (rationalPoints Y.H) :=
  Set.range fun p : A.N.rows Y.E => Y.E.project p.val.val

/-- Forget the auxiliary lift. -/
def downstairs (A : LocalMatching M Y) (p : A.N.rows Y.E) : baseRows A :=
  ⟨Y.E.project p.val.val, p, rfl⟩

/-- X.3.5 (1) on the domain of VIII.4.4, for the ordinary and endoscopic
integrals of the given weighted comparison. -/
def epsilonRow (A : LocalMatching M Y) (p : A.N.rows Y.E) : tests00 G.tests q X →ₗ[ℂ] ℂ :=
  (almostAuxiliaryValue A p).comp
    (epsilon (EpsilonSchwartz.leviChart (sourceChart M)) G.tests q X L.L.regular
      C.invariant.integral (C.E.integral C.stable))

/-- The factors are functions on the elliptic targets downstairs. -/
abbrev Factors := ∀ e : C.E.Idx, baseRows (C.E.levi e).pair → ℂ

/-- A specified family of multipliers satisfying key hypothesis 1. -/
def Multiplies (laws : DescentLaws.{0}) (s : Factors C) : Prop :=
  (∀ e, IsLocallyConstant (s e)) ∧
  ∀ e (p : (C.E.levi e).pair.N.rows (C.E.levi e).Y.E) (f : tests00 G.tests q X),
    epsilonRow C q X (C.E.levi e).pair p f = s e (downstairs (C.E.levi e).pair p) *
      auxiliaryValue (C.E.levi e).pair p (L.constant laws f.val)

/-- Key hypothesis 1 of X.3.5 for the elliptic data of this Levi comparison. -/
def KeyOne (laws : DescentLaws.{0}) : Prop := ∃ s : Factors C, Multiplies C q X laws s

/-- Equality of weighted integrals at all ambient strongly regular points. -/
def Agrees (f : G.tests.Q) : Prop := ∀ i : L.L.regular,
  C.E.integral C.stable (M.tests.eval i.val) f = C.invariant.integral (M.tests.eval i.val) f

/-- Both sides of key hypothesis 1 transform together for central changes
of lift and normalized changes of the auxiliary chart. -/
def Covariance : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G M : SourceSpace F}
    {t : LocalTriplet G} {L : SourceLevi G M} (C : ComparisonInputs t L)
    {Z : Type w} [TopologicalSpace Z] (q : G.tests.Index → Z) (X : Set Z)
    (laws : DescentLaws.{0}) (f : tests00 G.tests q X) (a : ℂ)
    {Y : StableSpace F} (A : LocalMatching M Y) (p : A.N.rows Y.E),
    let relation := fun {V : StableSpace F} (B : LocalMatching M V) (r : B.N.rows V.E) =>
      epsilonRow C q X B r f = a * auxiliaryValue B r (L.constant laws f.val)
    (∀ (r : A.N.rows Y.E) (c : rationalPoints Y.E.C.toGrp),
      geometricConjugate Y.φ (Y.E.includeCenter c * p.val.val) r.val.val →
      (relation A r ↔ relation A p)) ∧
    ∀ {V : StableSpace F} (B : LocalMatching M V) (T : Transition Y.S V.S) (I : ChartIso Y.θ V.θ),
      Transition.Normalization A.A B.A T I → ∀ r : B.N.rows V.E,
      I.paired Y.E V.E p.val r.val → (relation B r ↔ relation A p)

/-- Inversion for the particular elliptic family defining the weighted integral. -/
def Inversion : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G M : SourceSpace F}
    {L : SourceLevi G M} (E : LeviTransfers L) (_laws : DescentLaws.{0})
    (x : (sourceChart M).almost.Q),
    x = 0 ↔ ∀ e (p : (E.levi e).pair.N.rows (E.levi e).Y.E),
      almostAuxiliaryValue (E.levi e).pair p x = 0

/-- The first reduction on p. 1165. On each allowed test, agreement is equivalent
to vanishing of its transferred constant term wherever the multiplier is nonzero. -/
def Reduction : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G M : SourceSpace F}
    {t : LocalTriplet G} {L : SourceLevi G M} (C : ComparisonInputs t L)
    {Z : Type w} [TopologicalSpace Z] (q : G.tests.Index → Z) (X : Set Z)
    {B : Type v} [TopologicalSpace B] (r : Regular M.α → B)
    (P : Parameters (EpsilonSchwartz.leviChart (sourceChart M)) r)
    (θ : G.tests.Q →ₗ[ℂ] (sourceChart M).almost.Q),
    Realizes (EpsilonSchwartz.leviChart (sourceChart M)) G.tests r q X L.L.regular
      C.invariant.integral (C.E.integral C.stable) P θ
      (epsilon (EpsilonSchwartz.leviChart (sourceChart M)) G.tests q X L.L.regular
        C.invariant.integral (C.E.integral C.stable)) →
    ∀ (laws : DescentLaws.{0}) (s : Factors C), Multiplies C q X laws s →
      (∀ f : tests00 G.tests q X, Agrees C f.val ↔
        ∀ e (p : (C.E.levi e).pair.N.rows (C.E.levi e).Y.E),
          s e (downstairs (C.E.levi e).pair p) ≠ 0 →
          auxiliaryValue (C.E.levi e).pair p (L.constant laws f.val) = 0) ∧
      ((∀ e δ, s e δ = 0) → ∀ f : tests00 G.tests q X, Agrees C f.val) ∧
      (X = ∅ → (∀ e δ, s e δ = 0) → ∀ f : G.tests.Q, Agrees C f)

/-- The nonarchimedean inversion and the vanishing reduction in X.3.5. -/
def Statement : Prop := Covariance.{w} ∧ Inversion ∧ Reduction.{v,w}

end Langlands.Stabilization.Local.PadicKey
