import Langlands.Endoscopy.LieTrace.OrbitalEscape
import Langlands.Algebra.JacobsonMorozov

/-! # The rational triple of a nonzero null direction -/

namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u

/-- Every nonzero null direction in the Lie algebra of a connected reductive group
in characteristic zero belongs to a rational `sl₂` triple. -/
def NullTripleStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G → ∀ z : Space G,
    z ≠ 0 → NullDirection G z → ∃ h f : Space G, IsSl2Triple h z f

end Langlands.Endoscopy.LieTrace
