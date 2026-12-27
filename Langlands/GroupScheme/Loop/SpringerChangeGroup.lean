import Langlands.GroupScheme.Loop.ConjugatePicard
import Langlands.GroupScheme.OrbitGerbe

/-! # Change of the disc group in an affine Springer action -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

open FppfTorsor

/-- An equivariant isomorphism of the spaces over a disc, preserving the
reference section, identifies the two local Picard actions. -/
def SpringerChangeGroupStatement : Prop :=
  ∀ {k : CommRingCat.{u}} {G H J L : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
    [IsAffineHom G.X.hom] [Smooth G.X.hom] [IsAffineHom H.X.hom] [Smooth H.X.hom]
    [IsAffineHom J.X.hom] [Smooth J.X.hom] [IsCommMonObj J.X]
    [IsAffineHom L.X.hom] [Smooth L.X.hom] [IsCommMonObj L.X]
    {D : SpringerDatum G} {E : SpringerDatum H} [IsAffineHom D.V.hom] [IsAffineHom E.V.hom]
    {C C' : Over (Spec (CommRingCat.of (PowerSeries k)))} [IsSeparated C.hom] [IsSeparated C'.hom]
    {χ : D.V ⟶ C} {χ' : E.V ⟶ C'}
    (F : D.CentralizerFamily J χ) (F' : E.CentralizerFamily L χ'),
    IsOrbitStabilizer F.hom D.gamma → IsOrbitStabilizer F'.hom E.gamma →
    ∀ (e : G ≅ H) (v : D.V ≅ E.V), D.gamma ≫ v.hom = E.gamma →
    (∀ {T : Over (Spec (CommRingCat.of (PowerSeries k)))} (g : T ⟶ G.X) (x : T ⟶ D.V),
      (g • x) ≫ v.hom = (g ≫ e.hom.hom.hom) • (x ≫ v.hom)) →
    ∃ (j : J ≅ L) (i : Picard.ActionIso (F.functorAction Set.univ) (F'.functorAction Set.univ)),
      j.hom ≫ F'.hom = F.hom ≫ e.hom ∧ i.group = Picard.extensionIso j ∧
      ∀ (A : CommAlgCat.{u} k) (x : D.fibre.toFunctor.obj A),
        (i.space.hom.app A x).val = extendClass twistedTorsorStatement e.hom A x.val

end Langlands.GroupScheme.Loop
