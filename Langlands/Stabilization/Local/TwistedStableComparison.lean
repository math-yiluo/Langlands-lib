import Langlands.Stabilization.Local.TwistedStableChart
import Langlands.Stabilization.Local.StableComparison

/-! # The stable comparison on measured auxiliary rows -/

noncomputable section
open Classical MeasureTheory
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open CompactSystem GMFamily Spectral Chamber Schwartz
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Y : StableSpace F}
  {T : MeasuredTree.{w} Y} {O : LowerChart Y}

/-- The projected constant terms at a node. The compact maps commute with
the auxiliary projection, and the projected ordinary maps admit compact recursion. -/
structure ProjectedTheta (G : MeasuredNode.{w} Y) (O : LowerChart Y) where
  sys : CompactSystem (fun g => auxOrdinary (G.B.V g))
  compatible : ∀ l g, l < g → ∀ f u,
    (G.B.W l).space.tests.classOf u = G.S.cφ l g f →
    sys.cφ l g (G.A.proj g f) = (auxOrdinary (G.B.V l)).classOf (G.A.proj l u)
  φ : ∀ g, (auxOrdinary (G.B.V g)).Test →ₗ[ℂ] O.almost.Q
  recursion : sys.Recursion φ (sys.compactTheta φ)

namespace MeasuredTree.Construction
variable (R : T.Construction)

/-- The full dual is used only as a domain for the link lemma. -/
def extended (i : T.Node) : Dist Y.tests →ₗ[ℂ] Dist (T.ordinary i) :=
  (R.base i).exists_extend.choose

def projected (A : ∀ i, ProjectedTheta (T.R i) O) : Row T.ordinary O.almost.Q :=
  fun i => (A i).sys.compactTheta (A i).φ ⊤

def theta (A : ∀ i, ProjectedTheta (T.R i) O) : Row T.ordinary O.almost.Q :=
  R.system.subtract (projected A)

end MeasuredTree.Construction

open MeasuredTree.Construction

/-- Inputs to the link and the spectral comparison at a specified node. -/
structure MeasuredComparison (R : T.Construction) (A : ∀ i, ProjectedTheta (T.R i) O)
    (i : T.Node) where
  L : T.Node → Type
  [order : ∀ k, PartialOrder (L k)]
  [bottom : ∀ k, OrderBot (L k)]
  [top : ∀ k, OrderTop (L k)]
  [finite : ∀ k, Fintype (L k)]
  V : ∀ k, L k → Type
  [add : ∀ k l, AddCommGroup (V k l)]
  [modV : ∀ k l, Module ℂ (V k l)]
  Q : Dist Y.tests → ∀ k l, Module.Dual ℂ (V k l)
  θ : ∀ k l, (T.ordinary k).Q →ₗ[ℂ] V k l
  link : ∀ d ∈ stableGeom Y,
    StableSystem.LinkData.{0,0,0,0,0,0,0,0,0,0} R.system R.extended d (Q d) θ
  E : Type
  [norm : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [dim : FiniteDimensional ℝ E]
  a : Submodule ℝ E
  Λ : AddSubgroup a
  full : FullLattice Λ
  σ : Measure (RealTorus Λ)
  [haar : σ.IsAddHaarMeasure]
  [mass : IsProbabilityMeasure σ]
  Rep : Type
  tr : Rep → O.almost.Q →ₗ[ℂ] (Torus Λ → ℂ)
  Dc : Rep → R.system.ChamberData a Λ
  Lev : Type
  C : Lev → Type
  [addC : ∀ l, AddCommGroup (C l)]
  [modC : ∀ l, Module ℂ (C l)]
  cst : ∀ l, O.almost.Q →ₗ[ℂ] C l
  vanishes : ∀ ρ, (Dc ρ).Vanishes σ (tr ρ) (projected A)
  polynomial : ∀ ρ y, tr ρ (O.ofCompact y) ∈ regular Λ
  separation : ∀ y, (∀ l, cst l (O.ofCompact y) = 0) →
    (∀ ρ, tr ρ (O.ofCompact y) (point Λ 0) = 0) → O.ofCompact y = 0
  j : O.almost.Q →ₗ[ℂ] V i ⊥
  lowest : θ i ⊥ = j.comp (R.theta A i)
  eval : ∀ p y, Q (Y.tests.eval p) i ⊥ (j y) = O.almost.eval p y
  deep : ∀ ρ (x : (T.ordinary i).Q), ∃ w ν : parabolics ((Dc ρ).roots i) a → (a →ₗ[ℝ] ℝ),
    IsDeep w ν ((Dc ρ).poles i x)
  higher : ∀ x, R.π i x = 0 → ∀ l, l ≠ ⊥ → θ i l x = 0
  cusp : ∀ x, R.π i x = 0 → ∀ l, cst l (R.theta A i x) = 0

def TwistedStableComparisonStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {Y : StableSpace F}
    {N : Type} {B : CentralTower Y N} (P : BottomAverage B) (O : LowerChart Y),
    P.Realizes O →
    ∀ {T : MeasuredTree.{w} Y} (R : T.Construction) (A : ∀ i, ProjectedTheta (T.R i) O)
      (i : T.Node), MeasuredComparison R A i →
        (∃! U : (T.stableTests i).Q →ₗ[ℂ] O.almost.Q,
          ∀ x, U (R.π i x) = R.theta A i x) ∧
        ∀ d x, R.row i d (R.π i x) = R.raw d i x

end Langlands.Stabilization.Local.Twisted
