import Langlands.Ngo.Hitchin.FamilyPoints
import Langlands.Ngo.Hitchin.ParameterStack
import Langlands.Ngo.Hitchin.PicardFamilyComponents
import Langlands.AlgebraicGeometry.Stacks.CoarseSpace

/-! # Component equality for unframed Picard families -/

universe u
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.AlgebraicGeometry.EtaleFamilyComponents Langlands.AlgebraicGeometry.Stacks

namespace Langlands.Ngo.Hitchin

/-- A smooth family atlas for unframed torsor classes suffices to detect
agreement of geometric Picard components by an open of each étale test. -/
def PicardAtlasComponentsStatement : Prop :=
  ∀ {B : Scheme.{u}} (X : Over B) {A : Over B} {C : Over X.left}
    (J : CommGroupScheme C.left) [Smooth J.X.hom] (a : Parameter X C A)
    (h : GeometricCentralizersAffine X J a)
    (D : FamilyAtlas (isoClasses (parameterStack X J a))) [Smooth D.chart.hom],
    OpenEquality (picardFamilies X J a h)

end Langlands.Ngo.Hitchin
