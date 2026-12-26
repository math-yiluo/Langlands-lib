import Langlands.Geometry.Building.KPCharacterMoyPrasadParabolic
import Langlands.Geometry.Building.KPMoyPrasadParabolicProof
import Langlands.Geometry.Building.KPMoyPrasadDeeperNormalBasisProof
import Langlands.Geometry.Building.KPCharacterMoyPrasadParabolicTransport

/-! # Parabolic factorization and small normal subgroups for the character-defined filtration -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.BruhatTits.SpecialCompact
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Geometry.Building

/-- The character-defined groups at translated apartment points are the translated
groups of the character centralizer filtration. So the supplied-filtration factorization
and the deeper normal basis give the character-defined statement. -/
theorem characterMoyPrasadParabolic_of_statements
    (hdec : MoyPrasadParabolicDecompositionStatement.{u})
    (hbasis : MoyPrasadDeeperNormalBasisStatement.{u}) :
    CharacterMoyPrasadParabolicStatement.{u} := by
  intro F _ _ _ _ G _ P hP K Kplus
  let Zf := P.characterCentralizerFiltration hP
  have hK : K = fun x g r => (Zf.moyPrasad x r).map (MulAut.conj g).toMonoidHom := by
    funext x g r
    exact (P.characterMoyPrasad_smul hP g _ r).trans
      (congrArg _ (P.characterMoyPrasad_apartmentMap hP x r))
  have hKplus : Kplus = fun x g r => (Zf.moyPrasadPlus x r).map (MulAut.conj g).toMonoidHom := by
    funext x g r
    exact (P.characterMoyPrasadPlus_smul hP g _ r).trans
      (congrArg _ (P.characterMoyPrasadPlus_apartmentMap hP x r))
  have hZ := P.characterCentralizerFiltration_axioms hP
  refine ⟨?_, fun x g r => ?_⟩
  · rw [hK, hKplus]
    exact hdec F G P Zf hP hZ
  · have h := hbasis F G P Zf hP hZ (P.characterCentralizerFiltration_doubleRoot hP)
      (P.characterCentralizerFiltration_isOpen hP) x g r
    rw [hK]
    change CompactOpenNormalBasis ((Zf.moyPrasad x 0).map (MulAut.conj g).toMonoidHom) _ ∧ _
    rw [Zf.moyPrasad_zero x]
    exact h

/-- Moy–Prasad 1996, Theorem 4.2, for the character-defined weak and strict groups on the
reduced building, together with the compact-open normal basis of deeper groups. -/
theorem characterMoyPrasadParabolic : CharacterMoyPrasadParabolicStatement.{u} :=
  characterMoyPrasadParabolic_of_statements moyPrasadParabolicDecomposition
    moyPrasadDeeperNormalBasis

/-- At every point `y` of the reduced building and depth `r`, the deeper groups `G_{y,s}`,
`s > r`, are also a compact-open basis of normal subgroups of the strict group `G_{y,r+}`. -/
theorem characterMoyPrasadPlus_normalBasis
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (P : ParahoricBuildingData G) (hP : P.SatisfiesApartmentAxioms)
    (y : P.ReducedBuilding) (r : ℝ≥0) :
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    CompactOpenNormalBasis (P.characterMoyPrasadPlus hP y r)
      (Set.range fun s : Set.Ioi r => P.characterMoyPrasad hP y s) :=
  characterMoyPrasadPlus_normalBasis_of_parabolic characterMoyPrasadParabolic P hP y r

end Langlands.Geometry.Building
