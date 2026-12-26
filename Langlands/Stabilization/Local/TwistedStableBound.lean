import Langlands.Stabilization.Local.TwistedBounds
import Langlands.Stabilization.Local.TwistedPerturbation
import Langlands.Stabilization.Local.StableSupport
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryAction

/-! # Compact support on the auxiliary spaces in the stable subtraction -/

noncomputable section
open Filter Topology
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted CompactSystem
open HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {Y Z : StableSpace F}

/-- One ambient auxiliary space and the ordinary input for its compact recursion. -/
structure AuxiliaryStage (Y : StableSpace F) where
  ambient : StableSpace F
  levi : TargetLevi ambient Y
  ordinary : Source ambient.φ
  trivial : ordinary.ω = 1
  converges : ordinary.Converges
  J : stableGeom Y →ₗ[ℂ] Distribution (rationalPoints ambient.J)

abbrev AuxiliaryStage.tests (G : AuxiliaryStage Y) : Tests.{0,0} :=
  letI := G.ordinary.reductive.isAffineHom
  G.ordinary.tests G.converges

def upperChart (Y : StableSpace F) (D : Source Y.φ) (d : D.Converges) : SourceSpace F where
  G := Y.J
  affine := D.reductive.isAffineHom
  α := Y.φ
  D := D
  d := d

def PointPerturbation.HasLimit {L : SourceLevi X M} {p : rationalPoints M.G}
    (A : PointPerturbation.{0} L p) (u : Distribution (rationalPoints X.G)) : Prop :=
  ∃ c, ∀ f, Tendsto (A.sum c f) (𝓝[offRootWalls A.R A.a F A.D.χ] 1) (𝓝 (u f))

/-- A stable input can give a linear combination of upper point integrals.
The point formula takes the limit after summing the corrected perturbations. -/
def AuxiliaryStage.PointInput (G : AuxiliaryStage Y) : Prop :=
  ∃ D : Source Y.φ, D.ω = 1 ∧ ∃ d : D.Converges,
    ∃ r : SourceRestriction G.levi.W.up G.ordinary D,
    let L : SourceLevi (upperChart G.ambient G.ordinary G.converges) (upperChart Y D d) :=
      ⟨G.levi.W.up, r⟩
    ∀ δ O, StableSupport Y δ O → G.J δ ∈ Submodule.span ℂ
      {u : Distribution (rationalPoints G.ambient.J) |
        ∃ p, Y.E.project p ∈ closure O ∧ ∃ A : PointPerturbation.{0} L p, A.HasLimit u}

/-- The compact weighted recursion at one node of the stable subtraction. -/
structure AuxiliaryRecursion (Y : StableSpace F) where
  N : Type
  [order : PartialOrder N]
  [top : OrderTop N]
  [finite : Fintype N]
  group : N → AuxiliaryStage Y
  system : CompactSystem (fun n => (group n).tests)
  cI : ∀ n, stableGeom Y →ₗ[ℂ] Dist (group n).tests
  recursion : ∀ d, system.Recursion (fun n => (group n).J d) (fun n => cI n d)

attribute [instance] AuxiliaryRecursion.order AuxiliaryRecursion.top AuxiliaryRecursion.finite

/-- A dimension-decreasing system of transfers with fixed auxiliary Levi.
At each node the ordinary tests come from the upper group. -/
structure AuxiliaryTree (Y : StableSpace F) where
  Node : Type
  recursions : Node → AuxiliaryRecursion Y
  stable : StableSystem.{0,0,0,0,0} (fun g => ((recursions g).group ⊤).tests)
    (fun g => ((recursions g).group ⊤).ambient.tests) (WeilAt F)

namespace AuxiliaryTree
variable (B : AuxiliaryTree Y)

abbrev target (g : B.Node) := ((B.recursions g).group ⊤).ambient

/-- Stable subtraction in the dual of the geometric input space. -/
def row (g : B.Node) : stableGeom Y →ₗ[ℂ] Dist (B.target g).tests :=
  (B.stable.stable (fun i => ((B.recursions i).cI ⊤).flip) g).flip

def atTarget (g : B.Node) (h : B.target g = Z) :
    stableGeom Y →ₗ[ℂ] Dist Z.tests :=
  h ▸ B.row g

end AuxiliaryTree

/-- One recursion for each central parameter, evaluated on the prescribed target. -/
def RecursiveRows {e : LocalWeightedDatum M (WeilAt F)} (A : AmbientTransfers X e)
    (R : A.Rows) : Prop :=
  ∀ j, ∃ B : AuxiliaryTree e.Y, ∃ g : B.Node, ∃ h : B.target g = (A.E.target j).Y,
    R j = B.atTarget g h ∧ ∀ i n, ((B.recursions i).group n).PointInput

def TwistedStableBoundStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F],
    (∀ (Y : StableSpace F) (B : AuxiliaryTree Y) (d : stableGeom Y),
      let base := fun g => (B.recursions g).cI ⊤ d
      (∀ g, B.row g d = B.stable.stable base g) ∧
      (B.stable.Formula base (fun g => B.row g d) ↔ ∀ g, B.stable.Descends base g)) ∧
    ∀ {X M : SourceSpace F} {e : LocalWeightedDatum M (WeilAt F)}
      (A : AmbientTransfers X e) (R : A.Rows), RecursiveRows A R → StableRowSupport A R

end Langlands.Stabilization.Local.Twisted
