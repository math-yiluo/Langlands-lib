import Langlands.Endoscopy.LieKernel.Analysis

/-! # Finiteness of rational Cartan classes and of their Weyl groups -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis MeasureTheory Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

/-- Regular stabilizers have a finite transversal for rational conjugacy.
Each such stabilizer has finite index in its rational normalizer. -/
def CartansStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    Nonempty (Cartans G) ∧ ∀ x, Regular G x → 0 < weylOrder G x

end Langlands.Endoscopy.LieKernel
