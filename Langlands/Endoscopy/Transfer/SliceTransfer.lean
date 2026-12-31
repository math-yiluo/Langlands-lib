import Langlands.Endoscopy.Transfer.OrdinaryTransferReduction
import Langlands.Endoscopy.Transfer.SliceRestriction
import Langlands.Endoscopy.Transfer.StableSlice

/-! # Transfer through semisimple slices with ordinary lower data -/

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.Descent
open Langlands.GroupScheme SimultaneousTransfer Exponential
open scoped SimultaneousTransfer.PointInstances
universe u v z w

/-- Uniformly over the chosen rational classes the source orbits meet any
prescribed identity neighborhood once the auxiliary target is small. -/
def SmallSource {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y : StableSpace F}
    (A : LocalMatching X Y) : Prop :=
  ∀ U ∈ 𝓝 (1 : rationalPoints X.G),
    ∀ᶠ p in comap (fun p : Rows A => p.val.val) (𝓝 1),
      ∀ x : ↥(A.reps p).reps, ∃ m, (rationalTwist X.α).conj m x.val.val ∈ U

/-- Small lower classes imply uniform control modulo the ambient neutral
centralizer. For ordinary lower data one obtains both this smallness and
matching at the identity, hence transfer on a cover by measured slices. -/
def SliceTransferStatement : Prop :=
  (∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F} {Y : StableSpace F}
    {S : Type w} {T : Type z} [TopologicalSpace S] [TopologicalSpace T]
    {A : LocalMatching X Y} {C : Parameters A S T} {t : T} (D : Chart.{u,v,z,w} C t)
    (i : D.I) (B : SliceCoordinates X (D.M i) (D.src i)),
    SmallSource (D.lower i) → D.CompactTransport i B) ∧
  (LieGlobal.OrdinaryKernelStatement → LieTrace.OrdinaryUnitStatement →
  Tempered.ExponentialRelativeFactorStatement → Tempered.ImageDescentStatement →
  Tempered.GeometricChartStatement.{0} → Tempered.SmallStableStatement.{0} →
  Tempered.StableDiscriminantStatement.{0} → Tempered.OrdinaryCutoffStatement →
  Tempered.QuasiSplitRowsStatement → Tempered.OrdinarySourceChartStatement.{0,0} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F} {Y : StableSpace F}
    (A : LocalMatching X Y),
    (Nonempty (OrdinaryGroupData A) → AtIdentity A ∧ SmallSource A) ∧
    ∀ {S : Type w} {T : Type z} [TopologicalSpace S] [TopologicalSpace T]
      (C : Parameters A S T), ZeroDimensionalSpace T →
      (∀ t, (∀ᶠ p in C.near t, A.N.locus Y.E p.val = ∅) ∨
        ∃ D : Chart.{0,v,z,w} C t, D.Relative ∧ D.TargetGeometry ∧
          ∀ i, Nonempty (OrdinaryGroupData (D.lower i)) ∧
            ∃ B : SliceCoordinates X (D.M i) (D.src i), D.SliceMeasures i B) →
      ∀ f : X.tests.Test, ∃ g : Y.tests.Test, Matches A.A f g)

end Langlands.Endoscopy.Transfer.Descent
