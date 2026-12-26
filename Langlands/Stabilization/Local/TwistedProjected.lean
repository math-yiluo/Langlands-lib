import Langlands.Stabilization.Local.TwistedPerturbation
import Langlands.Stabilization.Local.TwistedStableBound

/-! # Passing singular compact bounds through auxiliary central extensions -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted CompactSystem
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {Y Z : StableSpace F}

/-- Ordinary orbital classes on the group above the central extension. -/
structure UpperSource (Y : StableSpace F) where
  D : Source Y.φ
  trivial : D.ω = 1
  d : D.Converges

def UpperSource.space (U : UpperSource Y) : SourceSpace F where
  G := Y.J
  affine := U.D.reductive.isAffineHom
  α := Y.φ
  D := U.D
  d := U.d

/-- At each intermediate Levi use the upper chart of the specified auxiliary
inclusion. The point expansion concerns only the uncorrected input. -/
structure UpperRecursion (Y : StableSpace F) where
  N : Type
  [order : PartialOrder N]
  [top : OrderTop N]
  [finite : Fintype N]
  V : N → StableSpace F
  incl : ∀ n, TargetLevi (V n) Y
  U : UpperSource Y
  W : ∀ n, UpperSource (V n)
  measures : ∀ n, SourceRestriction (incl n).W.up (W n).D U.D
  I : ∀ n, InvariantInputs (X := (W n).space) (M := U.space)
    ⟨(incl n).W.up, measures n⟩
  points : ∀ n, PointExpansion.{w} (I n)
  system : CompactSystem (fun n => (W n).space.tests)
  cI : sourceGeom U.space → Row (fun n => (W n).space.tests) ℂ
  recursion : ∀ d, system.Recursion (fun n => (I n).J d) (cI d)
  base : stableGeom Y → Dist (W ⊤).space.tests
  lift : ∀ d O, StableSupport Y d O →
    ∃ u P, Carried (M := U.space) u P ∧ Y.E.project '' P ⊆ closure O ∧ base d = cI u ⊤

attribute [instance] UpperRecursion.order UpperRecursion.top UpperRecursion.finite

/-- Stable subtraction with a compact ordinary row at each node. -/
structure ProjectedSystem (Y : StableSpace F) where
  Node : Type
  R : Node → UpperRecursion.{w} Y
  S : StableSystem.{0,0,0,0,0} (fun i => ((R i).W ⊤).space.tests)
    (fun i => ((R i).V ⊤).tests) (WeilAt F)

namespace ProjectedSystem
variable (B : ProjectedSystem.{w} Y)

abbrev target (i : B.Node) := (B.R i).V ⊤

def atTarget (i : B.Node) (h : B.target i = Z) (d : stableGeom Y) : Dist Z.tests :=
  h ▸ (B.S.stable (fun j => (B.R j).base d) i : Dist (B.target i).tests)

end ProjectedSystem

/-- The stable terms used at the ambient endoscopic parameters. -/
def ProjectedRows {e : LocalWeightedDatum M (WeilAt F)} (A : AmbientTransfers X e)
    (R : A.Rows) : Prop :=
  ∀ j, ∃ B : ProjectedSystem.{w} e.Y, ∃ i : B.Node, ∃ h : B.target i = (A.E.target j).Y,
    ∀ d : stableGeom e.Y, R j d = B.atTarget i h d

def TwistedProjectedStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F],
    (∀ {Y : StableSpace F} (B : ProjectedSystem.{w} Y) (i : B.Node),
      (∀ f, ∃ Ω : Set (rationalPoints Y.H), IsCompact Ω ∧
        ∀ d O, StableSupport Y d O →
          Disjoint O (saturation (Conjugators (rationalTwist Y.θ)) Ω) →
          B.S.stableIntegral (fun j => (B.R j).base d) i f = 0) ∧
      ∀ f, ∃ Ω : Set (rationalPoints Y.H), IsCompact Ω ∧
        ∀ d O, StableSupport Y d O →
          Disjoint O (saturation (Conjugators (rationalTwist Y.θ)) Ω) →
          B.S.stable (fun j => (B.R j).base d) i f = 0) ∧
    ∀ {X M : SourceSpace F} {e : LocalWeightedDatum M (WeilAt F)}
      (A : AmbientTransfers X e) (R : A.Rows), ProjectedRows.{w} A R → StableRowSupport A R

end Langlands.Stabilization.Local.Twisted
