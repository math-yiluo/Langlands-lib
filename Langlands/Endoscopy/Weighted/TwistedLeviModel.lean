import Langlands.Endoscopy.Weighted.LocalExponential
import Langlands.Endoscopy.Weighted.TwistedUnitIntegral
import Langlands.GroupScheme.IntegralModel.Iso
import Langlands.GroupScheme.IntegralModel.UnramifiedModelDescent
import Langlands.GroupScheme.InnerAutomorphism
import Langlands.GroupScheme.Rational.ParabolicWhiteheadIsomorphism
import Langlands.GroupScheme.Reductive.Pinning
import Langlands.GroupScheme.RelativeLevi.Basic

/-! # Integral parabolic and Levi data for a twisted hyperspecial space -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme GroupScheme.GaloisPointComparison LocalGalois.Separable
open Langlands.AlgebraicGeometry.PointTopology

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- Over the maximal unramified extension, the origin action becomes
pinned after inner correction by an integral point of the pinning torus.
The torus is contained in the specified Levi. -/
structure PinnedTwistCorrection (A : LocalFieldIntegralModel F G) (m : M ⟶ G)
    (δ : G ≅ G) where
  θ : CategoryTheory.Aut G
  finite : IsOfFinOrder θ
  integral : A.Iso A θ.asIso
  pin : SplitPinning (baseChanged F (inertiaFixedField F) G)
  inLevi : pin.torus.toGrp ⟶ baseChanged F (inertiaFixedField F) M
  inclusion : inLevi ≫ (GroupScheme.baseChange (baseMap F (inertiaFixedField F))).map m =
    pin.inclusion
  pinned : pin.Iso pin
  lift : pinned.groupIso =
    (GroupScheme.baseChange (baseMap F (inertiaFixedField F))).mapIso θ.asIso
  t : rationalPoints pin.torus.toGrp
  t_integral : rationalPoints.map pin.inclusion t ∈ A.baseChangeUnramified.integralPoints
  correction : pinned.groupIso =
    (GroupScheme.baseChange (baseMap F (inertiaFixedField F))).mapIso δ ≪≫
      innerIso _ (rationalPoints.map pin.inclusion t)

local instance twistedLeviTopology (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X

/-- Integral models in good position with a parabolic, a Levi, and the
action of the chosen rational origin of the twisted hyperspecial coset. -/
structure TwistedLeviModel {X : Type v} (B : TwistedSpace (rationalPoints G) X)
    (U : TwistedUnit B) (m : M ⟶ G) where
  charZero : CharZero F
  bound : WaldspurgerGroupBound F G
  ambient : LocalFieldIntegralModel F G
  levi : LocalFieldIntegralModel F M
  redG : IsReductive ambient.group
  redM : IsReductive levi.group
  level : U.K = ambient.integralPoints
  levelM : U.K.comap (rationalPoints.map m) = levi.integralPoints
  inclusion : levi.Hom ambient m
  P : GroupScheme (Spec (CommRingCat.of ↥𝒪[F]))
  p : P ⟶ ambient.group
  l : levi.group ⟶ P
  parabolic : IsRelativeParabolicSubgroup p
  isLevi : IsRelativeLeviSubgroup l
  factor : l ≫ p = inclusion.hom
  δ : G ≅ G
  δM : M ≅ M
  origin : rationalPoints.mapEquiv δ = B.ad U.origin
  preserves : m ≫ δ.hom = δM.hom ≫ m
  act : ambient.Iso ambient δ
  actM : levi.Iso levi δM
  actP : P ≅ P
  preservesP : p ≫ act.iso.hom = actP.hom ≫ p
  preservesM : l ≫ actP.hom = actM.iso.hom ≫ l
  pinning : PinnedTwistCorrection ambient m δ

namespace TwistedLeviModel

variable {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {m : M ⟶ G} (D : TwistedLeviModel B U m)

/-- The rational automorphism of the Levi used for fixed characters. -/
def leviAction : rationalPoints M ≃* rationalPoints M := rationalPoints.mapEquiv D.δM

theorem twist (x : rationalPoints M) :
    rationalPoints.map m (D.leviAction x) = B.ad U.origin (rationalPoints.map m x) := by
  rw [← D.origin]
  change (x ≫ D.δM.hom.hom.hom) ≫ m.hom.hom = (x ≫ m.hom.hom) ≫ D.δ.hom.hom.hom
  rw [Category.assoc, Category.assoc]
  exact congrArg (fun f : M ⟶ G => x ≫ f.hom.hom) D.preserves.symm

end TwistedLeviModel
end Langlands.Endoscopy.Weighted
