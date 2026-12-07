import Langlands.Cohomology.ArtinComparison.ProperGAGAFibre
import Langlands.Cohomology.ArtinComparison.ProperGAGAOfFrames

/-! # Proper GAGA for finite locally free algebras from vector-bundle GAGA -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Cohomology.ArtinComparison

namespace AlgebraicAlgebraAtlas

variable {R : Over (Spec (.of ℂ))} {A : (complexPoints R).Sheaf CommRingCat}
variable {s : complexHolomorphicSheaf R ⟶ A}
variable (G : AlgebraicAlgebraAtlas s) [Smooth R.hom] [IsProper R.hom]

/-- The algebraization as a complex scheme. -/
def algebraizationOver : Over (Spec (.of ℂ)) :=
  Over.mk (G.algebraizationHom ≫ R.hom)

/-- The structure morphism of the algebraization as a morphism of complex schemes. -/
def algebraizationOverHom : G.algebraizationOver ⟶ R :=
  Over.homMk G.algebraizationHom rfl

/-- The section and fibre comparisons over an open subscheme of the base. -/
def finiteGAGAComparison {X Y : Over (Spec (.of ℂ))} (j : X ⟶ R) [IsOpenImmersion j.left]
    (q : Y ⟶ X) (i : Y ⟶ G.algebraizationOver)
    (h : IsPullback q.left i.left j.left G.algebraizationOverHom.left) :
    FiniteGAGAComparison s j q where
  sectionMap := G.squareSectionMap h
  sectionMap_restrict := G.squareSectionMap_restrict h
  fibreEquiv U hU x := G.squareFibreEquiv h U hU x
  fibreEquiv_tmul U hU x b := G.squareFibreEquiv_tmul h U hU x b

end AlgebraicAlgebraAtlas

/-- Proper GAGA for finite locally free analytic algebras follows from the existence of
algebraic frame atlases and the algebraicity of holomorphic sections of algebraic cocycles. -/
theorem properFiniteLocallyFreeGAGA_of_frames : ProperFiniteLocallyFreeGAGAOfFramesStatement := by
  intro hVB hH0 R _ _ A s hA
  obtain ⟨F⟩ := hVB R A s hA
  obtain ⟨G⟩ := AlgebraicFrameAtlas.nonempty_algebraicAlgebraAtlas (s := s) hH0 F
  refine ⟨G.algebraizationOver, G.algebraizationOverHom, ?_, ?_, ?_⟩
  · exact (inferInstance : IsFinite G.algebraizationHom)
  · exact (inferInstance : Flat G.algebraizationHom)
  · intro X Y j _ q i h
    exact ⟨G.finiteGAGAComparison j q i h⟩

end Langlands.Cohomology.ArtinComparison
