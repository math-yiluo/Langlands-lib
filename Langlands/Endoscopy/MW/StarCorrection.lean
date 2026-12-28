import Langlands.Endoscopy.MW.CentreGalois
import Langlands.GroupScheme.Reductive.StarAction
import Langlands.GroupScheme.Reductive.SemilinearPinningCoherence

/-! # Realizing the star action on a pinned torus by inner correction -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open GaloisPointComparison CentralFibre
universe u

attribute [local instance] SplitPinning.towerAffine

/-- The semilinear map on points of the pinned torus obtained by lifting
its based star action to the pinning. -/
def starTorusPoint {F k : Type u} [Field F] [Field k] [Algebra F k]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (d : GaloisPinningData F k G) (σ : k ≃ₐ[F] k)
    (t : rationalPoints d.toSplitPinning.torus.toGrp) :
    rationalPoints d.toSplitPinning.torus.toGrp :=
  rationalPoints.map (CommGroupScheme.groupHom
    (d.toSplitPinning.semilinearPinnedIso σ.toRingEquiv (d.starAction σ)).torusIso.hom)
    (baseChangeBasePoint (galoisBaseMap F k σ) d.toSplitPinning.torus.toGrp t)

/-- The canonical semilinear pinned lift of the star action equals scalar
descent followed by conjugation by a geometric point. The same point
corrects the pinning and realizes the star action on the embedded torus. -/
def StarCorrectionStatement : Prop :=
  ∀ {F k : Type u} [Field F] [Field k] [Algebra F k] [IsAlgClosed k]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (d : GaloisPinningData F k G) (σ : k ≃ₐ[F] k),
    ∃ v : rationalPoints (baseChanged F k G),
      (d.toSplitPinning.semilinearPinnedIso σ.toRingEquiv (d.starAction σ)).groupIso =
        descentBaseChangeIso (algebraBaseMap F k) (galoisBaseMap F k σ)
          (galoisBaseMap_over F k σ) G ≪≫ (baseChanged F k G).innerIso v ∧
      IsCorrection d.toSplitPinning σ v ∧
      ∀ t, rationalPoints.map d.toSplitPinning.inclusion (starTorusPoint d σ t) =
        v * rationalConjugate F k G σ (rationalPoints.map d.toSplitPinning.inclusion t) * v⁻¹

end Langlands.Endoscopy.MW
