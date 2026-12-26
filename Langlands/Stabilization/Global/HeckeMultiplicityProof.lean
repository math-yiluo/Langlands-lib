import Langlands.Stabilization.Global.HeckeMultiplicityCopy
import Langlands.Stabilization.Global.HeckeMultiplicityTrace

/-! # Ordinary multiplicities in an adelic Hecke fibre -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Global

universe r

/-- The trace of the fibre operator expands over the parts of the fibre with their
actual multiplicities, which are positive when finite, and each part of the fibre is
realized on the symmetric Hecke spaces by its chosen copy. -/
theorem heckeMultiplicity : HeckeMultiplicityStatement.{r} := by
  intro F _ _ X _ _ D Q q t c
  refine ⟨fun a h => D.mult_pos_of_finiteDimensional a h, fun f ht => D.fibreTrace q t c f ht,
    fun hall a σ => ⟨D.copyTestAction a.val σ fun f => ?_,
      D.realizes_copyTestAction a.val σ _⟩⟩
  exact ((D.fibreTrace q t c f (hall f)).1 a).2.1

end Langlands.Stabilization.Global
