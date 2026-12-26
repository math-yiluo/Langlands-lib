import Langlands.Endoscopy.Generic.EvenAction
import Langlands.Endoscopy.Generic.EvenOrbitProof
import Langlands.Endoscopy.Generic.AdjointTopology

/-! # Closedness and Haar measure for the even special orthogonal group -/

namespace Langlands.Endoscopy.Generic
open EvenOrthogonal HarmonicAnalysis
open scoped _root_.Matrix

/-- Topology and right invariance of Haar measure for the even special orthogonal group. -/
theorem evenAction : EvenActionStatement := by
  intro F _ _ _ _ _ m d G
  let := evenAdjoint m d
  let A := Matrix (Index m) (Index m) F
  let : T2Space F := t2Space_of_finiteDimensional F F
  let : IsModuleTopology F A := isModuleTopology_matrix F _ _
  have hc : Continuous fun g : Aˣ => g.valᵀ * gram m d * g.val :=
    (Units.continuous_val.matrix_transpose.mul continuous_const).mul Units.continuous_val
  have hd : Continuous fun g : Aˣ => g.val.det := Units.continuous_val.matrix_det
  have h : IsClosed (G : Set Aˣ) :=
    (isClosed_eq hc (continuous_const (y := gram m d))).inter
      (isClosed_eq hd (continuous_const (y := (1 : F))))
  refine AdjointTopology.properties F G (lieSpace m d) h (fun _ _ => rfl) ?_
  intro _ _ _ _
  exact (evenOrbit F m d 0).1

end Langlands.Endoscopy.Generic
