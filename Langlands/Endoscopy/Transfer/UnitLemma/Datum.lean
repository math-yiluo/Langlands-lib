import Langlands.Endoscopy.Transfer.Unramified

/-! # Hyperspecial levels for the unramified group unit identity -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Transfer.UnitLemma
open Langlands.GroupScheme SimultaneousTransfer Spherical
open scoped SimultaneousTransfer.PointInstances
universe u

section Data
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}

/-- MW I.6.1 (4)(a) in the chart of `Source`: the source level is the group of
integral points of a reductive model of `G`. The twisted hyperspecial set is
`U.K` times the base point of the chart, which `U.preserves` normalizes. -/
structure SourceHyperspecial {D : Source α} (U : SourceLevel D) where
  model : IntegralModel ↥𝒪[F] F G
  reductive : IsReductive model.group
  level : (U.K : Set (rationalPoints G)) = model.integralPoints

/-- Waldspurger §4.4 (H5)–(H7) and §4.8, MW I.6.2–I.6.3 in the auxiliary chart:
reductive models of the endoscopic group `H` and of the auxiliary group `J`,
a model of the central torus, model morphisms over the two maps of `E`, the
level `V.L` equal to the integral points of `J`, a twist preserving the integral
points of `H`, and the stable Haar measure giving them mass one. -/
structure TargetHyperspecial {S : Stable E} (V : AuxiliaryLevel S) where
  endoscopic : IntegralModel ↥𝒪[F] F H
  auxiliary : IntegralModel ↥𝒪[F] F J
  center : IntegralModel ↥𝒪[F] F E.C.toGrp
  endoscopicReductive : IsReductive endoscopic.group
  auxiliaryReductive : IsReductive auxiliary.group
  centerReductive : IsReductive center.group
  includeCenter : center.Hom auxiliary E.i
  project : auxiliary.Hom endoscopic E.π
  level : (V.L : Set (rationalPoints J)) = auxiliary.integralPoints
  preserves : ∀ y, rationalPoints.mapEquiv θ y ∈ endoscopic.integralPoints ↔
    y ∈ endoscopic.integralPoints
  mass : S.dg (endoscopic.integralPoints : Set (rationalPoints H)) = 1

end Data

end Langlands.Endoscopy.Transfer.UnitLemma
