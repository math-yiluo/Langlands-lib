import Langlands.Endoscopy.Tempered.ShellDescentStatement
import Langlands.Endoscopy.Tempered.SplitOrbitScalingStatement

/-! # Descent to the nilpotent cone in split classical groups -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.SplitBC
open Filter HarmonicAnalysis Tempered

/-- Eventual invariance at fixed translation levels and conic
vanishing imply concentration on the nilpotent cone and an eventual
finite-dimensional bound at one translation level. -/
def SplitShellStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (b : Family) (n : ℕ),
    letI := adjointAction b n F
    ∀ [ContinuousSMul (points b n F) (lieSpace b n F)]
      (p : Fˣ) (R : ℕ → Distribution (lieSpace b n F)),
      let N := {x : lieSpace b n F | IsNilpotent x.val}
      Tendsto (fun h : ℕ => (p : F) ^ h) atTop (𝓝 0) →
      LatticeInvariance (points b n F) R → ConicVanishing p N R → LocalHoweBounds N R

end Langlands.Endoscopy.SplitBC
