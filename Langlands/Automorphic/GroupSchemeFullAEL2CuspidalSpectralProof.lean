import Langlands.Automorphic.GroupSchemeFullAEL2CuspidalSpectralStatement
import Langlands.Automorphic.GroupSchemeFullAEL2CuspidalCompactnessProof
import Langlands.Automorphic.GroupSchemeFullAEL2CuspidalDecompositionProof
import Langlands.Automorphic.GroupSchemeFullAEL2CuspidalSmoothTraceClassReduction

/-! # Cuspidal trace class and discrete decomposition -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.Automorphic.GroupSchemeFunctions

open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme Langlands.Analysis

/-- Closedness, smooth trace class and finite-multiplicity Hilbert
decomposition for the original cuspidal subspace and right action. -/
theorem groupSchemeFullAEL2CuspidalSpectral :
    GroupSchemeFullAEL2CuspidalSpectralStatement.{u} := by
  intro F _ _ G _ _ hPD hG T i hi _ I _ e hc _
  dsimp only
  refine ⟨(fullAEL2CuspidalClosedSubmodule F G hPD hG T i hi I e hc).isClosed, ?_,
    groupSchemeFullAEL2CuspidalDecomposition F G hPD hG T i hi I e hc
      (groupSchemeFullAEL2CuspidalCompactness F G hPD hG T i hi I e hc)⟩
  apply groupSchemeFullAEL2CuspidalSmoothTraceClass_of_convolution integratedActionConvolution
    F G hPD hG T i hi I e hc
  let hsmooth := hG.smoothDimension_spec
  obtain ⟨_, σ, hσ⟩ := affineLinearEmbeddingStatement F G hG.isAffineHom inferInstance
  obtain ⟨_, ρ, hn, hρ, _⟩ := exists_positiveMatrixEmbedding_of_isClosedSubgroup
    σ hσ hsmooth (adelicDifferentialCommutator_of_smooth F G hsmooth)
  intro f hf htest
  exact (groupSchemeCuspidalConvolutionCompact T i hi I e hc hG ρ hPD hn hρ f hf htest).1

end Langlands.Automorphic.GroupSchemeFunctions
