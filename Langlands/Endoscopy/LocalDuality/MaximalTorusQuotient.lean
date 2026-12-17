import Langlands.Endoscopy.LocalDuality.TorusRestriction
import Langlands.GroupScheme.AlgebraicFundamentalGroupWeyl
import Langlands.GroupScheme.CentralIsogeny.SimplyConnectedCorootImage

/-! # Integral kernel of the map from a maximal torus -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.TorusPointsTensorGalois
open scoped _root_.CategoryTheory.MonObj

universe u

/-- A root datum of the maximal torus after passage to a separable closure. -/
def IsGeometricDatum (F K : Type u) [Field F] [Field K] [Algebra F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (G : GroupScheme (Spec (CommRingCat.of F)))
    (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) {I : Type u}
    (P : RootDatum I (characterLattice (baseChanged F K T))
      (cocharacterLattice (baseChanged F K T))) : Prop :=
  haveI := (connectedReductiveFieldExtensionStatement F K G hG).isAffineHom
  IsRootDatumOf (T := baseChanged F K T) ((GroupScheme.baseChange (algebraBaseMap F K)).map i) P

/-- Geometric cocharacters of a maximal torus present the algebraic fundamental
 group with kernel the integral coroot span. -/
def MaximalTorusQuotientStatement : Prop :=
  TorusFundamentalStatement.{u} →
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (i : T.toGrp ⟶ G), IsMaximalTorus i →
    Function.Surjective (torusFundamentalMap F K T hT G hG i) ∧
    ∀ {I : Type u} (P : RootDatum I (characterLattice (baseChanged F K T))
      (cocharacterLattice (baseChanged F K T))), IsGeometricDatum F K T G hG i P →
      LinearMap.ker (torusFundamentalMap F K T hT G hG i).toLinearMap = P.corootSpan ℤ

end Langlands.Endoscopy.LocalDuality
