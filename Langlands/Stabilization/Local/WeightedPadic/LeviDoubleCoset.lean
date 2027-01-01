import Langlands.Stabilization.Local.WeightedPadic.GradedMackeyCells

/-! # Uniqueness of a leading representative up to the inducing Levi -/

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells
open GroupScheme Endoscopy.SimultaneousTransfer
open scoped CategoryTheory.MonObj Endoscopy.SimultaneousTransfer.PointInstances

/-- Among representatives transporting the Levi, a parabolic double coset
is already determined up to multiplication on the left by the inducing Levi. -/
def LeviDoubleCoset : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M L N : SourceSpace F}
    (C : SourceLevi M L) (D : SourceLevi M N) (x y : rationalPoints M.G),
    Transport C D x → Transport C D y → project C D x = project C D y →
    ∃ m : rationalPoints N.G, y = D.L.chart.i m * x

#check LeviDoubleCoset

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells
