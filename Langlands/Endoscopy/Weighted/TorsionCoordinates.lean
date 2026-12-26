import Langlands.Endoscopy.Weighted.TorsionAlignment
import Langlands.GroupScheme.Reductive.QuasiSplit

/-! # An unramified maximal torus and adjoint coordinates for the connected centralizer

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, pp. 151–152, and the
manuscript *L'endoscopie tordue n'est pas si tordue, intégrales orbitales*, §5.3(iv),
p. 60. The proposition below is the geometric input of the descent there: for a torsion
point `eps` of the endoscopic group of a reference diagram whose connected centralizer `E`
is quasi-split and has a reductive integral model, a `TorsionPosition` exists, together with
adjoint coordinates on the centralizer of its torus whose common kernel centralizes the
geometric points of `E`.
-/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme CharZeroLocalField Langlands.Geometry.Building

/-- **An unramified torus position with adjoint coordinates.** Let `D` be a reference diagram
over a nonarchimedean local field `F` of characteristic zero, `eps` a geometric point of its
endoscopic group `H` of finite order prime to the residue characteristic, and `α` an
automorphism of `H` acting on geometric points by conjugation by `eps`. Let `j : E ⟶ H` be the
connected fixed subgroup of `α`, assumed quasi-split and with a reductive integral model. Then
there is a `TorsionPosition` of `eps` whose torus admits `AdjointCoordinates` with common kernel
centralizing the image of the geometric points of `E`. -/
def TorsionCoordinatesStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F},
    let A := CommAlgCat.of F (SeparableClosure F)
    ∀ (eps : D.H.affinePoints A) (α : Aut D.H)
      (E : GroupScheme (Spec (CommRingCat.of F))) (j : E ⟶ D.H),
      DiagramTorsion (residueChar F) eps →
      D.H.affinePointsTarget α.asIso.hom A = (MulAut.conj eps).toMonoidHom →
      IsConnectedFixed α j → IsQuasiSplit E →
      ∀ M : IntegralModel ↥𝒪[F] F E, IsReductive M.group →
        ∃ P : TorsionPosition D eps, Nonempty (P.AdjointCoordinates (E.affinePointsTarget j A).range)

end Langlands.Endoscopy.Weighted.Unramified
