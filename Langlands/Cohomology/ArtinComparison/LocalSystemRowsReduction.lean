import Langlands.Cohomology.ArtinComparison.LocalSystemRowsReductionStatement
import Langlands.Cohomology.ArtinComparison.ElementaryFibrationFibre
import Langlands.Cohomology.ArtinComparison.SmoothComplexContractibleBasis
import Langlands.Cohomology.LocallyTrivialDirectImage

/-!
# Cohomology rows of elementary fibrations from local triviality and fibre cohomology

`artinElementaryFibrationLocalSystemRowsReduction` proves
`ArtinElementaryFibrationLocalSystemRowsReductionStatement`: local triviality of an elementary
fibration on complex points, together with the cohomology of punctured curves, gives the
classical cohomology rows of the fibration.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Local triviality of elementary fibrations on complex points and the cohomology of
punctured curves imply the classical cohomology rows of elementary fibrations. -/
theorem artinElementaryFibrationLocalSystemRowsReduction :
    ArtinElementaryFibrationLocalSystemRowsReductionStatement := by
  intro hLT hFC S X _ _ _ _ f hf R _ M _ C D K
  have : D.Additive := ordinaryPushforward_additive S X f R
  let I := injectiveResolution C
  have key := LocallyTrivialDirectImage.directImage_rows ((schemePointTopCatFunctor ℂ ℂ).map f) R
    (OpenRestriction.constantSheafIso R _ M) I
    (fun b W hW => exists_isOpen_contractibleSpace_complexPoints S b hW)
    (fun b => by
      obtain ⟨V, hV, hb, F, _, e, he⟩ := hLT S X f hf b
      exact ⟨V, hV, hb, F, inferInstance, ⟨e, he⟩,
        fibre_lcCohomology f b hFC hf F (LocallyTrivialDirectImage.fibreHomeomorph e he hb) R M⟩)
  exact ⟨fun i => (key.1 i).of_iso (I.isoRightDerivedObj D (i + 2)), key.2.1, key.2.2⟩

end Langlands.Cohomology.ArtinComparison
