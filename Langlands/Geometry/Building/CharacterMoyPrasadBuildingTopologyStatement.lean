import Langlands.Geometry.Building.CharacterMoyPrasadTopologyStatement
import Langlands.Geometry.Building.KPCharacterMoyPrasad

/-! # Topology of the classical Moy–Prasad filtration on the reduced building -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.BruhatTits.IntegralModels
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Geometry.Building

/-- The topology and jumps of both depth families at any point, with a parahoric
model realizing the zero-plus subgroup as its reductive reduction kernel. -/
def CharacterMoyPrasadBuildingTopologyStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (P : ParahoricBuildingData G) (hP : P.SatisfiesApartmentAxioms) (y : P.ReducedBuilding),
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    let J := P.characterMoyPrasad hP y
    let Jplus := P.characterMoyPrasadPlus hP y
    HasMoyPrasadTopology (ringChar 𝓀[F]) J Jplus ∧
    P.IsParahoricAt y (J 0) ∧
    ∃ (D : RelativeComponentModelData ↥𝒪[F] F G) (Q : SpecialFibreQuotientData D),
      Q.IsReductiveQuotient ∧ D.neutral.integralPoints = J 0 ∧
      Q.positivePoints = Jplus 0 ∧
      Q.parahoricReduction.ker = (Jplus 0).subgroupOf D.neutral.integralPoints

end Langlands.Geometry.Building
