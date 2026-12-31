import Langlands.Stabilization.Local.RealInsertion
import Langlands.Endoscopy.GeometricTransfer.KDiagram
import Langlands.Endoscopy.GeometricTransfer.ArchMatching
import Langlands.Endoscopy.Transfer.ArchimedeanMatching
import Langlands.TraceFormula.Local.ConstantTerm.Basic

/-! # Archimedean regular transfer and the first key hypothesis of X.3.5 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3500
open CategoryTheory AlgebraicGeometry Filter
open Langlands.GroupScheme Langlands.Endoscopy Langlands.AlgebraicGeometry.PointTopology
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Classical Manifold ContDiff Topology
open scoped SimultaneousTransfer.PointInstances GeometricTransfer.RealStable

namespace Langlands.Stabilization.Local.RealKey
open Langlands.Stabilization.Local.Archimedean WeightedReal Weighted
open Langlands.TraceFormula.Local.ConstantTerm

structure Inputs : Prop where
  insertion : RealInsertion.Statement
  comparison : RealGeometricComparisonStatement.{0,0,0,0,0,0,0,0,0,0}
  link : RealIntegralLinkStatement
  regroup : LinkExpansion.RegroupStatement.{0,0,0,0,0}
  quotient : RealInvariantQuotientStatement

abbrev ambient (B : RealInsertion.System) (k : B.K) :=
  (B.O k).N.X (B.O k).N.top

/-- A real presentation of the local chart of the endoscopic Levi. -/
structure Data where
  X : RealLevi
  B : RealInsertion.System
  L : RealInsertion.Component B X
  constant : B.C.Q →ₗ[ℂ] X.tests.Q
  j : X.tests.Q →ₗ[ℂ] X.Iac
  inc : X.Includes j
  ev : Regular X.α → X.Iac →ₗ[ℂ] ℂ
  computes : RealInsertion.Computes X ev
  Y : RealStable
  W : Type
  [norm : NormedAddCommGroup W]
  [space : NormedSpace ℝ W]
  [charts : ChartedSpace W Y.points]
  [lie : LieGroup 𝓘(ℝ, W) ∞ Y.points]
  N : NormData X.α Y.θ
  b : N.Pairs Y.E → ℂˣ
  measures : CompatibleMeasures N X.D Y.S
  factors : FactorLaw N X.D Y.S b
  R : ∀ p : N.rows Y.E, N.Representatives Y.E p.val
  k : B.K
  levi : (B.O k).M = X
  parabolic : LeviChart (rationalTwist (ambient B k).α) (rationalTwist X.α)
  character : ∀ x, (ambient B k).D.ω (parabolic.i x) = X.D.ω x
  normalized :
    letI := rationalPoint_locallyCompactSpace ℝ (ambient B k).G
    ∀ f (r : (ambient B k).tests.Test), (ambient B k).tests.classOf r = (B.O k).test f →
      ∃ t : X.tests.Test, X.tests.classOf t = constant f ∧
      ∀ y, t.val.val y = parabolic.constantTerm (ambient B k).D.dg X.D.dg
        (ambient B k).D.ω r.val.val y
  links : B.Links
  density : RealInsertion.Density X
  regular : ∀ p, ∀ a ∈ (R p).reps, a ∈ L.regular
  point : ∀ p, ∀ a ∈ (R p).reps, HEq ((B.O k).dist (L.point a)).val
    (realSourceForm X.V X.D a X.orbital)
  other : ∀ p, ∀ a ∈ (R p).reps, ∀ l, l ≠ k → (B.O l).dist (L.point a) = 0
  dec : ∀ p, ∀ a ∈ (R p).reps, ∃ d, B.T d = L.point a

attribute [instance] Data.norm Data.space Data.charts Data.lie

namespace Data
variable (D : Data)

abbrev Test := D.B.C.Q
abbrev Row := ↥(D.N.rows D.Y.E)
def base : Set D.Y.points := Set.range fun p : D.Row => D.Y.E.project p.val.val
def down (p : D.Row) : D.base := ⟨D.Y.E.project p.val.val, p, rfl⟩

/-- Transfer in full-centralizer coordinates with the MW determinant. -/
def value (p : D.Row) : D.X.Iac →ₗ[ℂ] ℂ :=
  ∑ a ∈ (D.R p).reps, (ArchIntegrals.twistDet D.N * D.N.extend D.Y.E D.b p.val a.val *
    (sourceRoot D.N a : ℂ)) • D.ev a

def ordinary (p : D.Row) : D.Test →ₗ[ℂ] ℂ :=
  (D.value p).comp (D.j.comp D.constant)

def changed (p : D.Row) : D.Test →ₗ[ℂ] ℂ :=
  (D.value p).comp D.L.epsilon

def Germ (d : D.base) (a : D.base → ℂ) : Prop :=
  ∃ φ : D.Y.points → ℂ, ContMDiffAt 𝓘(ℝ, D.W) 𝓘(ℝ, ℂ) ∞ φ d.val ∧
    ∀ᶠ e in 𝓝 d, φ e.val = a e

/-- Conditions on the regular transfer rows, prior to proportionality. -/
structure Regularity : Prop where
  continuous : ∀ f, Continuous (fun p => D.ordinary p f) ∧ Continuous (fun p => D.changed p f)
  align : ∀ p q : D.Row, geometricConjugate D.Y.θ (D.down p).val (D.down q).val →
    ∃ c : rationalPoints D.Y.E.C.toGrp,
      geometricConjugate D.Y.φ (D.Y.E.includeCenter c * p.val.val) q.val.val ∧
      (D.R p).reps = (D.R q).reps
  sections : ∀ d : D.base, ∃ σ : D.base → D.Row, (∀ e, D.down (σ e) = e) ∧
    ∀ f, D.Germ d (fun e => D.ordinary (σ e) f) ∧ D.Germ d (fun e => D.changed (σ e) f)
  detects : ∀ p : D.Row, (∃ f, D.ordinary p f ≠ 0) ∨
    ∀ᶠ e in 𝓝 (D.down p), ∀ q : D.Row, D.down q = e → (D.R q).reps = ∅

def reached : Set D.Row := {p | ∀ f, D.ordinary p f = 0 → D.changed p f = 0}

def Canonical (s : D.base → ℂ) : Prop :=
  (∀ d, D.Germ d s) ∧
  (∀ d e : D.base, geometricConjugate D.Y.θ d.val e.val → s d = s e) ∧
  (∀ p f, D.changed p f = s (D.down p) * D.ordinary p f) ∧
  ∀ p, (∀ f, D.ordinary p f = 0) → s (D.down p) = 0

end Data

def Statement : Prop :=
  Inputs → ∀ D : Data, D.Regularity → Dense D.reached →
    (∀ p, ∀ a ∈ (D.R p).reps, ∀ d, D.B.T d = D.L.point a → ∀ f,
      D.ev a (D.L.epsilon f) = D.B.endoscopic d f - D.B.S.ordinary (D.L.point a) f) ∧
    (∀ p f g, D.changed p f * D.ordinary p g = D.changed p g * D.ordinary p f) ∧
    ∃! s : D.base → ℂ, D.Canonical s

#check Data.value
#check Data.Canonical
#check Statement

end Langlands.Stabilization.Local.RealKey
