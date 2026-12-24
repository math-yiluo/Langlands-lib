import Langlands.Geometry.Building.KPCharacterMoyPrasad
import Langlands.Geometry.Building.Admissible.Maps

/-! # Transport of the geometric-character Moy–Prasad groups between KP realizations -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

/-- **Canonical transport between KP realizations.** Let `P` and `P'` be parahoric building
data of the same connected reductive group `G` over a nonarchimedean local field, both
satisfying the apartment axioms, and let `θ` be an automorphism of `G`. There is exactly one
`θ`-admissible map `Ψ : B(P) → B(P')` of reduced buildings (KP Definition 14.0.1 and
Lemma 14.0.5). Every `θ`-admissible map is bijective, and `θ` carries the geometric-character
Moy–Prasad group of `P` at `y` and depth `r`, and its strict version at `r+`, onto the
corresponding groups of `P'` at `Ψ y`. -/
def CharacterMoyPrasadTransportStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (P P' : ParahoricBuildingData G) (hP : P.SatisfiesApartmentAxioms)
    (hP' : P'.SatisfiesApartmentAxioms) (θ : G ≅ G),
    (∃! Ψ : P.ReducedBuilding → P'.ReducedBuilding,
      ValuationBuildingData.IsAdmissibleMap P.toValuationBuildingData
        P'.toValuationBuildingData θ.hom Ψ) ∧
    ∀ Ψ : P.ReducedBuilding → P'.ReducedBuilding,
      ValuationBuildingData.IsAdmissibleMap P.toValuationBuildingData
        P'.toValuationBuildingData θ.hom Ψ →
      Function.Bijective Ψ ∧
      ∀ (y : P.ReducedBuilding) (r : ℝ≥0),
        (P.characterMoyPrasad hP y r).map (rationalPoints.map θ.hom) =
            P'.characterMoyPrasad hP' (Ψ y) r ∧
          (P.characterMoyPrasadPlus hP y r).map (rationalPoints.map θ.hom) =
            P'.characterMoyPrasadPlus hP' (Ψ y) r

end Langlands.Geometry.Building
