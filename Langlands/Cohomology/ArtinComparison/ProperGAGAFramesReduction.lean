import Langlands.Cohomology.ArtinComparison.AnalyticLocallyFreeDescentProof
import Langlands.Cohomology.ArtinComparison.ProperLocallyFreeAlgebraization
import Langlands.Cohomology.ArtinComparison.ProperGAGAFrames

/-! # Algebraic frame atlases from proper GAGA for locally free modules -/

open AlgebraicGeometry CategoryTheory

namespace Langlands.Cohomology.ArtinComparison

/-- **Algebraic frame atlases from the algebraization of holomorphic vector bundles.** If every
finite locally free holomorphic module on a smooth proper complex scheme is the analytification
of a module of finite presentation, then every finite locally free analytic algebra on a smooth
proper complex scheme has an algebraic frame atlas. -/
def ProperAnalyticAlgebraFrameAtlasReductionStatement : Prop :=
  ProperAnalyticLocallyFreeAlgebraizationStatement → ProperAnalyticAlgebraFrameAtlasStatement

/-- The algebraization of finite locally free holomorphic modules, together with the descent of
local freeness along analytification (`analyticLocallyFreeDescent`), gives an algebraic frame
atlas for every finite locally free analytic algebra on a smooth proper complex scheme. -/
theorem properAnalyticAlgebraFrameAtlasReduction :
    ProperAnalyticAlgebraFrameAtlasReductionStatement := by
  intro hAlg R _ _ A s hs
  have hM := isFiniteLocallyFreeAnalyticAlgebra_iff_module.mp hs
  obtain ⟨F, hFP, ⟨e⟩⟩ := hAlg R (analyticAlgebraModule s) hM
  have hF : IsFiniteLocallyFreeModule F :=
    analyticLocallyFreeDescent R F hFP (hM.of_iso e.symm)
  exact nonempty_algebraicFrameAtlas_of_finiteLocallyFree e hF

end Langlands.Cohomology.ArtinComparison
