import Langlands.Endoscopy.Transfer.ExponentialTransfer
import Langlands.Endoscopy.Tempered.OrdinaryCutoffStatement
import Langlands.Endoscopy.Tempered.SmallStableStatement

/-! # Ordinary source representatives from comparison on a chart -/

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology
namespace Langlands.Endoscopy.Transfer.Exponential
open Langlands.GroupScheme SimultaneousTransfer Weighted Weighted.RationalLie LieTrace
open scoped SimultaneousTransfer.PointInstances GroupScheme.Lie.FieldLie Weighted.RationalLie
attribute [local instance] actualDescentLieTop

section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y : StableSpace F}
  (A : LocalMatching X Y) (D : LieKernel.OrdinaryData X.G Y.H) (L : Chart X.α)
  (y : Space Y.H) (p : Descent.Rows A)

/-- Agreement of the two matching loci restricted to the source chart. -/
def OnSourceChart : Prop :=
  IsLieExponential Y.H y (Y.E.project p.val.val) ∧
  ∀ x : L.U, D.image y x.val ↔ (L.exp x).val ∈ A.N.locus Y.E p.val

/-- A source Lie transversal indexed by the prescribed rational representatives. -/
structure SourceClasses where
  R : LieKernel.Orbits X.G {x | D.image y x}
  src : Fin R.n ≃ ↥(A.reps p).reps
  src_mem : ∀ i, R.point i ∈ L.U
  src_exp : ∀ i, (L.exp ⟨R.point i, src_mem i⟩).val = (src i).val.val
  src_reg : ∀ i, LieKernel.Regular X.G (R.point i)
  src_det : ∀ i, lieDiscriminantFactor F (R.point i) ≠ 0

end

/-- Local comparison for small rows and square homogeneity suffice to recover
geometric stability everywhere and both full transversals near zero. -/
def SourceClassesStatement : Prop :=
  Tempered.GeometricChartStatement.{0} → Tempered.SmallStableStatement.{0} →
  Tempered.OrdinaryCutoffStatement →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F} {Y : StableSpace F}
    (A : LocalMatching X Y) (D : LieKernel.OrdinaryData X.G Y.H) (L : Chart X.α)
    {S : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom S.X.hom]
    [LocallyOfFiniteType S.X.hom] (C : OrdinaryContext (AlgebraicClosure F) X.G S Y.H),
    OrdinaryGeometry C D → OrdinaryFinite (AlgebraicClosure F) D →
    (ordinarySource (AlgebraicClosure F) D).AdmitsCutoffs (ordinaryTarget (AlgebraicClosure F) D) →
    Tempered.KernelRows.Homogeneous D →
    (∀ᶠ y in 𝓝 (0 : Space Y.H), y ∈ D.rows → (∃ x : L.U, D.image y x.val) →
      ∃ p : Descent.Rows A, OnSourceChart A D L y p) →
    (∀ y ∈ D.rows, ∀ x, D.image y x →
      {z | D.image y z} = LieKernel.stable X.G (AlgebraicClosure F) x) ∧
    ∀ᶠ y in 𝓝 (0 : Space Y.H), y ∈ D.rows → {x | D.image y x} ⊆ L.U ∧
      ∀ p : Descent.Rows A, OnSourceChart A D L y p →
        ((A.N.locus Y.E p.val).Nonempty → ∃ x, D.image y x) →
        A.N.locus Y.E p.val ⊆ L.V ∧ Nonempty (SourceClasses A D L y p)

end Langlands.Endoscopy.Transfer.Exponential
