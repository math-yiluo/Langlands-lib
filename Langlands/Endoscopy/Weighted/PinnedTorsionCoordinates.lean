import Langlands.Endoscopy.Weighted.DiagramTorusInertia
import Langlands.Endoscopy.Weighted.TorsionCoordinates

/-! # Torsion coordinates from an unramified pinned torus -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme CharZeroLocalField Langlands.Geometry.Building

/-- The pinned version of the torsion-coordinate criterion uses splitting
of the chosen torus over the inertia fixed field and a rational chamber.
It makes no assumption on an integral model of the fixed group. -/
def PinnedTorsionCoordinatesStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F},
    let A := CommAlgCat.of F (SeparableClosure F)
    ∀ (eps : D.H.affinePoints A) (α : Aut D.H)
      (m : DiagramPinned F (SeparableClosure F)) (j : m.group ⟶ D.H),
      DiagramTorsion (residueChar F) eps →
      D.H.affinePointsTarget α.asIso.hom A = (MulAut.conj eps).toMonoidHom →
      IsConnectedFixed α j → m.RationalChamber → m.UnramifiedTorus →
        ∃ P : TorsionPosition D eps, Nonempty (P.AdjointCoordinates (m.group.affinePointsTarget j A).range)

end Langlands.Endoscopy.Weighted.Unramified
