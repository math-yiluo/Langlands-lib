import Langlands.Endoscopy.LieKernel.Analysis

/-! # Local boundedness of normalized orbital integrals on one Cartan -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis MeasureTheory Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

/-- For coherent measures, each normalized orbital integral is locally bounded on the Cartan
subalgebra of a regular point: every point of that Cartan has a neighbourhood on which the
normalized orbital integral is bounded at the regular points whose rational centralizer is the
torus of the given regular point. -/
def OrbitalLocalBoundStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ (ψ : UnitaryAdditiveCharacter F) (P : Kernel G ψ),
      CoherentMeasures G P.dg P.measures →
      ∀ (f : SchwartzBruhat (Space G)) x, Regular G x → ∀ H ∈ Cartan G x,
        ∃ U ∈ 𝓝 H, ∃ c : ℝ,
          ∀ y ∈ U, Regular G y → torus G y = torus G x → ‖P.J y f‖ ≤ c

end Langlands.Endoscopy.LieKernel
