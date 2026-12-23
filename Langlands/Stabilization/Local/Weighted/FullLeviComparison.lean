import Langlands.Stabilization.Local.Weighted.WeightedQuotient
import Langlands.Stabilization.Local.Weighted.SourceExtension

/-! # Local endoscopic coordinates and the full Levi formulas -/

noncomputable section
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.HarmonicAnalysis

namespace Langlands.Stabilization.Local.Weighted

universe u w
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (X : SourceSpace F) (W : Type w) [Group W] [TopologicalSpace W]

/-- A matrix datum together with its auxiliary target and the matching of
regular orbital integrals in the chosen source and target measures. -/
structure LocalWeightedDatum where
  dual : TwistedMatrixLGroup W
  cocycle : W → ComplexGL dual.n
  datum : EndoscopicDatum dual cocycle
  Y : StableSpace F
  pair : LocalMatching X Y
  transfer : X.tests.Q →ₗ[ℂ] Y.tests.Q
  matchesTests : pair.rows.IsTransfer transfer

variable {X W}

/-- The same matching in the coordinates used by the weighted sums. -/
def LocalWeightedDatum.entry (e : LocalWeightedDatum X W) : WeightedTransfer X.tests W where
  dual := e.dual
  cocycle := e.cocycle
  datum := e.datum
  target := e.Y.tests
  rows := e.pair.rows
  transfer := e.transfer
  isTransfer := e.matchesTests

/-- When the source Levi is the whole group, the unique ambient term at a
Levi datum is that datum itself. Its stable integral is evaluation. -/
def fullLeviTerm (e : LocalWeightedDatum X W) : Dist e.Y.tests →ₗ[ℂ] Dist X.tests :=
  endoscopicWeighted (fun _ : Unit => e.entry) (matrixCenterIndex e.datum)
    (fun _ => (LinearMap.id : Dist e.Y.tests →ₗ[ℂ] Dist e.Y.tests))

/-- Ordinary invariant evaluation, pulled back to compact tests. -/
def fullLeviJ (X : SourceSpace F) : Dist X.tests →ₗ[ℂ] Distribution (GroupScheme.rationalPoints X.G) :=
  X.tests.classOf.dualMap

/-- The stable difference has empty correction set in the full Levi case. -/
def fullLeviStable (X : SourceSpace F) : Dist X.tests →ₗ[ℂ] Dist X.tests :=
  stableWeighted (fun i : Empty => (i.elim : WeightedTransfer X.tests Unit))
    LinearMap.id (fun i => i.elim)

end Langlands.Stabilization.Local.Weighted
