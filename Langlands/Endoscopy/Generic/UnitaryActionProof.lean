import Langlands.Endoscopy.Generic.UnitaryAction
import Langlands.Endoscopy.Generic.UnitaryOrbitProof
import Langlands.Endoscopy.Generic.AdjointTopology

/-! # Closedness and Haar measure for the unitary group -/

namespace Langlands.Endoscopy.Generic
open UnitaryRegular QuasiSplitUnitary Tempered.TraceCartan HarmonicAnalysis UnitaryLowerRank

/-- Topology and right invariance of Haar measure for the quasi-split unitary group. -/
theorem unitaryAction : UnitaryActionStatement := by
  intro F _ _ _ _ _ a _ n G
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_complete F
  let := LocalField.FiniteExtension.normedField F (Extension a)
  let := LocalField.FiniteExtension.normedAlgebra F (Extension a)
  let := unitaryAdjoint a n
  let : IsModuleTopology F (Extension a) := isModuleTopologyOfFiniteDimensional
  let : IsModuleTopology F (Mat a n) := isModuleTopology_matrix F _ _
  have hc : Continuous fun g : (Mat a n)ˣ => sigma a n g.val * J a n * g.val :=
    (((continuous_of_linearMap' (sigma a n)).comp Units.continuous_val).mul
      continuous_const).mul Units.continuous_val
  have h : IsClosed (G : Set (Mat a n)ˣ) := by
    convert isClosed_eq hc (continuous_const (y := J a n)) using 1
    exact Set.ext (fun g => unitary_mem a n g)
  refine AdjointTopology.properties F G (lieSpace a n) h (fun _ _ => rfl) ?_
  intro _ _ _ _
  exact (unitaryOrbit F a n 0).1

end Langlands.Endoscopy.Generic
