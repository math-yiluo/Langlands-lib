import Langlands.Stabilization.Local.RealKey

/-! # Inverting real transfer on one set of rational orbits, MW X.3.5 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy Langlands.AlgebraicGeometry.PointTopology
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Classical Manifold ContDiff Topology
open scoped SimultaneousTransfer.PointInstances GeometricTransfer.RealStable

namespace Langlands.Stabilization.Local.RealTransferBlock

open Langlands.Stabilization.Local.Archimedean WeightedReal Weighted

variable (D : RealKey.Data)

/-- Change the endoscopic target, keeping the Levi, its ordinary evaluations
and the inserted difference fixed. -/
structure Target where
  Y : RealStable
  W : Type
  [norm : NormedAddCommGroup W]
  [space : NormedSpace ℝ W]
  [charts : ChartedSpace W Y.points]
  [lie : LieGroup 𝓘(ℝ, W) ∞ Y.points]
  N : NormData D.X.α Y.θ
  b : N.Pairs Y.E → ℂˣ
  measures : CompatibleMeasures N D.X.D Y.S
  factors : FactorLaw N D.X.D Y.S b
  R : ∀ p : N.rows Y.E, N.Representatives Y.E p.val
  regular : ∀ p, ∀ a ∈ (R p).reps, a ∈ D.L.regular
  point : ∀ p, ∀ a ∈ (R p).reps, HEq ((D.B.O D.k).dist (D.L.point a)).val
    (realSourceForm D.X.V D.X.D a D.X.orbital)
  other : ∀ p, ∀ a ∈ (R p).reps, ∀ l, l ≠ D.k → (D.B.O l).dist (D.L.point a) = 0
  dec : ∀ p, ∀ a ∈ (R p).reps, ∃ d, D.B.T d = D.L.point a

attribute [instance] Target.norm Target.space Target.charts Target.lie

variable {D}

def Target.key (T : Target D) : RealKey.Data :=
  { D with Y := T.Y, W := T.W, norm := T.norm, space := T.space, charts := T.charts,
           lie := T.lie, N := T.N, b := T.b, measures := T.measures,
           factors := T.factors, R := T.R, regular := T.regular, point := T.point,
           other := T.other, dec := T.dec }

def delta (T : Target D) (p : T.key.Row) (a : Regular D.X.α) : ℂ :=
  T.N.extend T.Y.E T.b p.val a.val

/-- The row permutations separate columns as in I.4.9. Only a nonempty
finite family of rows is needed for the left inverse. -/
structure Block (D : RealKey.Data) where
  reps : Finset (Regular D.X.α)
  J : Type
  [fj : Fintype J]
  [nj : Nonempty J]
  T : J → Target D
  p : ∀ j, (T j).key.Row
  common : ∀ j, ((T j).R (p j)).reps = reps
  separate : ∀ a ∈ reps, ∀ b ∈ reps, a ≠ b →
    ∃ (σ : Equiv.Perm J) (z : ℂ), z ≠ 1 ∧ ∀ j,
      (delta (T (σ j)) (p (σ j)) a)⁻¹ * delta (T (σ j)) (p (σ j)) b =
        z * ((delta (T j) (p j) a)⁻¹ * delta (T j) (p j) b)

attribute [instance] Block.fj Block.nj

namespace Block
variable (B : Block D)

def coeff (j : B.J) (a : Regular D.X.α) : ℂ :=
  ArchIntegrals.twistDet (B.T j).N * delta (B.T j) (B.p j) a *
    (sourceRoot (B.T j).N a : ℂ)

def recover (a : Regular D.X.α) (y : B.J → ℂ) : ℂ :=
  (Fintype.card B.J : ℂ)⁻¹ * ∑ j, (B.coeff j a)⁻¹ * y j

end Block

def Agrees (D : RealKey.Data) (a : Regular D.X.α) (f : D.Test) : Prop :=
  (∃ d, D.B.T d = D.L.point a) ∧
    ∀ d, D.B.T d = D.L.point a → D.B.S.ordinary (D.L.point a) f = D.B.endoscopic d f

def Statement : Prop :=
  RealKey.Inputs → ∀ (D : RealKey.Data) (B : Block D),
    (∀ a ∈ B.reps, ∀ x : D.X.Iac,
      B.recover a (fun j => (B.T j).key.value (B.p j) x) = D.ev a x) ∧
    (∀ a ∈ B.reps, ∀ d, D.B.T d = D.L.point a → ∀ f,
      D.B.endoscopic d f - D.B.S.ordinary (D.L.point a) f =
        B.recover a (fun j => (B.T j).key.changed (B.p j) f)) ∧
    ∀ f, (∀ a ∈ B.reps, Agrees D a f) ↔ ∀ j, (B.T j).key.changed (B.p j) f = 0

#check Target.key
#check Block.recover
#check Statement

end Langlands.Stabilization.Local.RealTransferBlock
