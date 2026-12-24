import Langlands.Endoscopy.LieKernel.Analysis

/-! # Harish-Chandra's bound for normalized orbital integrals on one Cartan -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis MeasureTheory Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

/-- For coherent measures, each normalized orbital integral is bounded on the regular
points whose rational centralizer is the torus of a given regular point. -/
def OrbitalBoundStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ (ψ : UnitaryAdditiveCharacter F) (P : Kernel G ψ),
      CoherentMeasures G P.dg P.measures →
      ∀ (f : SchwartzBruhat (Space G)) x, Regular G x →
        ∃ c : ℝ, 0 < c ∧ ∀ y, Regular G y → torus G y = torus G x → ‖P.J y f‖ ≤ c

end Langlands.Endoscopy.LieKernel
