import Langlands.Geometry.Building.KPCharacterMoyPrasad
import Langlands.Geometry.Building.KPMoyPrasadParabolic
import Langlands.BruhatTits.SpecialCompact.SmallSubgroupPredicates

/-! # Parabolic factorization of the character-defined Moy–Prasad groups -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.BruhatTits.SpecialCompact
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Geometry.Building

/-- Moy–Prasad 1996, Theorem 4.2, for the character-defined weak and strict groups
`G_{y,r}` and `G_{y,r+}` on the reduced building. Here `y = g · x` runs over the
translates of the points of the standard apartment. Every semistandard opposite
pair with common Levi has a single standard root presentation. In it, both orders
of the product of the intersections with the opposite radical, the Levi and the
radical are homeomorphisms at weak depth `r > 0` and strict depth `r ≥ 0`. The
factors are the Levi groups at a restricted point and the standard radical depth
groups, conjugated by `g`. The deeper groups `G_{y,s}`, `s > r`, are a compact-open
basis at the identity, normal in the parahoric `G_{y,0}` and in `G_{y,r}`. -/
def CharacterMoyPrasadParabolicStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (P : ParahoricBuildingData G) (hP : P.SatisfiesApartmentAxioms),
    let K := fun (x : P.Apartment) (g : rationalPoints G) (r : ℝ≥0) =>
      P.characterMoyPrasad hP (g • P.apartmentMap x) r
    let Kplus := fun (x : P.Apartment) (g : rationalPoints G) (r : ℝ≥0) =>
      P.characterMoyPrasadPlus hP (g • P.apartmentMap x) r
    HasMoyPrasadParabolicDecomposition (P.characterCentralizerFiltration hP) K Kplus ∧
    ∀ (x : P.Apartment) (g : rationalPoints G) (r : ℝ≥0),
      letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
      letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
      let B := Set.range fun s : Set.Ioi r => K x g s
      CompactOpenNormalBasis (K x g 0) B ∧ CompactOpenNormalBasis (K x g r) B

end Langlands.Geometry.Building
