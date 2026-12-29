import Langlands.Endoscopy.LieKernel.OrbitalBound
import Langlands.Representation.Hecke.TestFunction

/-! # An orbital bound at zero for a single test -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis MeasureTheory Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

/-- For each regular centralizer, some compact open neighbourhood of zero has a
characteristic function with bounded normalized orbital integrals near zero on the
regular locus with that centralizer. -/
def OrbitalOriginBoundStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ (ψ : UnitaryAdditiveCharacter F) (P : Kernel G ψ),
      CoherentMeasures G P.dg P.measures →
      ∀ x, Regular G x →
        ∃ (V : Set (Space G)) (hV : IsClopen V) (hVc : IsCompact V), 0 ∈ V ∧
          ∃ U ∈ 𝓝 (0 : Space G), ∃ c : ℝ, ∀ y ∈ U, Regular G y → torus G y = torus G x →
            ‖P.J y (Hecke.TestFunction.characteristic hV hVc)‖ ≤ c

/-- The one-test estimate at zero suffices for the full bound on each Cartan. -/
def OrbitalDilationStatement : Prop :=
  OrbitalOriginBoundStatement.{u} → OrbitalBoundStatement.{u}

end Langlands.Endoscopy.LieKernel
