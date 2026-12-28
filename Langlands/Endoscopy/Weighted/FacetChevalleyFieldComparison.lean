import Langlands.Endoscopy.Weighted.FacetCommonChevalley
import Langlands.GroupScheme.SplitExistence.BasedChevalleyPinning

/-! # Comparing Chevalley realizations over isomorphic fields -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Endoscopy.Nonstandard
open Langlands.GroupScheme.SplitExistence Matrix
open scoped CategoryTheory.MonObj

universe u v i x y

namespace Langlands.Endoscopy.Weighted.LeviCoordinates

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The common integral matrices identify both the points and the Lie kernels
of the two Chevalley group schemes over isomorphic algebraically closed fields.
The two fields can live in different universes. -/
def ChevalleyFieldComparisonStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W : Set D.I}
    {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] {p : SplitPinning G}
    {K' : Type v} [Field K'] {G' : GroupScheme (Spec (CommRingCat.of K'))}
    [IsAffineHom G'.X.hom] {q : SplitPinning G'}
    {L : LeviCoordinates p D W} {L' : LeviCoordinates q D W} (A : L.CommonChevalley L')
    {E : Type u} {E' : Type v} [Field E] [Field E'] [IsAlgClosed E] [IsAlgClosed E']
    (e : E ≃+* E') (H : A.left.ChevGroup E) (H' : A.right.ChevGroup E'),
    (∃ h : Lie.AffinePoints H.H E ≃* Lie.AffinePoints H'.H E',
      ∀ g, GeneralLinear.affinePointsEquiv (Fin A.data.n) (CommRingCat.of E')
        (CommAlgCat.of E' E') (h g ≫ H'.i.hom.hom) = GeneralLinearGroup.map e.toRingHom
          (GeneralLinear.affinePointsEquiv (Fin A.data.n) (CommRingCat.of E)
            (CommAlgCat.of E E) (g ≫ H.i.hom.hom))) ∧
    (∃ h : Additive (lieKernel H.H E) ≃+ Additive (lieKernel H'.H E'),
      ∀ z, H'.lieMat E' (h z) = (H.lieMat E z).map e)

end Langlands.Endoscopy.Weighted.LeviCoordinates
