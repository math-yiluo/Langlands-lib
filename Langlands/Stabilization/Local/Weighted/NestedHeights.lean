import Langlands.Stabilization.Local.Weighted.InvariantEstimate

/-! # Compact height laws for the proper summands of a perturbed row -/

noncomputable section
open Filter Topology Classical
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open HarmonicAnalysis Endoscopy.Weighted.OrbitalGerm Twisted GMFamily
open Endoscopy.Weighted.LogGerm (Torus)
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {L : SourceLevi X M} {p : rationalPoints M.G}

namespace PerturbedRows

/-- The compact multiplier identity at a marked source point. -/
def PointHeight (U : InvariantInputs L) (d : sourceGeom M) (p : rationalPoints M.G) : Prop :=
  ∀ b f, U.row d (X.tests.classOf ((twistedHeight X.α).compactCut b f)) =
    b ((twistedHeight X.α).height (L.L.chart.j p)) * U.row d (X.tests.classOf f)

/-- A change of coordinates on almost compact classes. Each output component
factors through one input component, in the sense of kernel inclusion. -/
def RespectsComponents (Y Y' : SourceSpace F)
    (e : (sourceChart Y).almost.Q →ₗ[ℂ] (sourceChart Y').almost.Q) : Prop :=
  ∀ y', ∃ y, ∀ x, (sourceChart Y).component y x = 0 →
    (sourceChart Y').component y' (e x) = 0

variable {A : PointPerturbation.{w} L p} {I : InvariantInputs L} (B : PerturbedRows A I)

/-- Identify the proper spectral maps and compact rows under a change of
charts, independently of the varying point at which they are evaluated. -/
def Restrictions : Prop :=
  (∀ k, ExtendsWeighted (sourceChart (I.levis k).Y) (B.base k).row (I.lower k)) ∧
  ∀ l j,
    let k := B.index l j
    let O := sourceChart (I.levis k).Y
    let Y' := ((B.ambient l).levis j).Y
    ∃ e : O.almost.Q →ₗ[ℂ] (sourceChart Y').almost.Q,
      RespectsComponents (I.levis k).Y Y' e ∧
      (∀ f, (B.ambient l).φ j f = e (I.φ k f)) ∧
      ∀ z, (((B.ambient l).lower j z).comp e).comp O.ofCompact =
        (B.branch l k ⟨j, rfl⟩).row z

end PerturbedRows
end Langlands.Stabilization.Local.Weighted
