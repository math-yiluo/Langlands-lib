import Langlands.Stabilization.Local.PadicKey
import Langlands.Stabilization.Local.Weighted.SourceStabilityStatement

/-! # Exceptional support of the weighted defect in the reduction of MW X.3.5 -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.PadicKey
open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Weighted Epsilon
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe v w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {G M : SourceSpace F}
  {t : LocalTriplet G} {L : SourceLevi G M} (C : ComparisonInputs t L)
  {Z : Type w} [TopologicalSpace Z] (Q : OrbitParameter G.α Z) (X : Set Z)

/-- As a distribution in the ambient test, the geometric discrepancy is
supported over the exceptional parameters. This uses raw test support. -/
def ExceptionalSupport : Prop := ∀ δ ∈ sourceGeom M,
  C.E.integral C.stable δ - C.invariant.integral δ ∈ (sourceTests G.d Q).supported X

/-- Finite rational orbit support gives finite support in the parameter
description of geometric distributions used in VIII.4.4. -/
def OrbitSupport : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (M : SourceSpace F)
    {B : Type v} [TopologicalSpace B] [T2Space B] [ZeroDimensionalSpace B]
    (R : OrbitParameter M.α B),
    sourceGeom M ≤ supportedOn M.tests (sourceTests M.d R).index Set.univ

/-- On each allowed test, strongly regular agreement extends to all geometric
inputs. For a finite exceptional set this identifies residual support with the
row criterion of X.3.5, and with no exceptional parameters gives II.1.16(i). -/
def SupportCriterion : Prop :=
  EvaluationStatement.{0,0,0,v} → SourceStabilityLaws.{0} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G M : SourceSpace F}
    {t : LocalTriplet G} {L : SourceLevi G M} (C : ComparisonInputs t L)
    {Z : Type w} [TopologicalSpace Z] [T2Space Z] [ZeroDimensionalSpace Z]
    (Q : OrbitParameter G.α Z) (X : Set Z)
    {B : Type v} [TopologicalSpace B] [T2Space B] [ZeroDimensionalSpace B]
    (R : OrbitParameter M.α B)
    (P : Parameters (EpsilonSchwartz.leviChart (sourceChart M)) (sourceTests M.d R).index)
    (θ : G.tests.Q →ₗ[ℂ] (sourceChart M).almost.Q),
    let q := (sourceTests G.d Q).index
    Realizes (EpsilonSchwartz.leviChart (sourceChart M)) G.tests (sourceTests M.d R).index
      q X L.L.regular C.invariant.integral (C.E.integral C.stable) P θ
      (epsilon (EpsilonSchwartz.leviChart (sourceChart M)) G.tests q X L.L.regular
        C.invariant.integral (C.E.integral C.stable)) →
    (∀ f : tests00 G.tests q X, Agrees C f.val ↔ ∀ δ ∈ sourceGeom M,
      C.E.integral C.stable δ f.val = C.invariant.integral δ f.val) ∧
    (X.Finite → (ExceptionalSupport C Q X ↔ ∀ f : tests00 G.tests q X, Agrees C f.val)) ∧
    ∀ (laws : DescentLaws.{0}) (s : Factors C), Multiplies C q X laws s →
      (X.Finite → (ExceptionalSupport C Q X ↔ ∀ (f : tests00 G.tests q X) e
        (p : (C.E.levi e).pair.N.rows (C.E.levi e).Y.E),
        s e (downstairs (C.E.levi e).pair p) ≠ 0 →
        auxiliaryValue (C.E.levi e).pair p (L.constant laws f.val) = 0)) ∧
      ((∀ e δ, s e δ = 0) → ExceptionalSupport C Q X) ∧
      (X = ∅ → (∀ e δ, s e δ = 0) → EndoscopicWeightedIdentity C)

/-- Support comparison and the conditional geometric conclusion. -/
def SupportStatement : Prop := OrbitSupport.{v} ∧ SupportCriterion.{v,w}

end Langlands.Stabilization.Local.PadicKey
