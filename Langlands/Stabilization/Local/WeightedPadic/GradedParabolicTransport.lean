import Langlands.Stabilization.Local.WeightedPadic.GradedMackeyCells

/-! # Change of parabolic on the orbital quotient of a twisted Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

/-- Transport of normalized constant terms modulo the neutral regular orbital kernel.
The factor `c` compares the actual Haar measures of the two Levi groups. -/
def TransportConstantTerm : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M L N : SourceSpace F}
    (C : SourceLevi M L) (D : SourceLevi M N) (x : rationalPoints M.G)
    (E : Transport C D x) (c : ℝ≥0), c ≠ 0 → L.D.dg.map E.f = c • N.D.dg →
    ∀ (f : SchwartzBruhat (rationalPoints M.G)) (g : SchwartzBruhat (rationalPoints N.G)),
    (∀ m, g (E.f m * E.a) = (c : ℂ) * ((M.D.ω x : ℂ) * C.L.chart.constant M.D.ω f m)) →
    g - D.L.chart.constantTest M.D.ω M.D.continuous f ∈ N.tests.kernel

/-- Twisted distribution density passes the orbital comparison to admissible traces. -/
def ParabolicConjugationReduction : Prop :=
  TransportConstantTerm → TwistedDensityStatement → ParabolicConjugation.{u}

#check TransportConstantTerm
#check ParabolicConjugationReduction

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells
