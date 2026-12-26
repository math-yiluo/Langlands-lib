import Langlands.Endoscopy.Generic.UnitaryOrbitOpen
import Langlands.Endoscopy.Generic.UnitaryRegularRankProof
import Langlands.Endoscopy.Generic.RegularFiber
import Langlands.HarmonicAnalysis.FiniteDimensionalQuotient
import Langlands.HarmonicAnalysis.LinearHaarScaling

/-! # Regular unitary orbits in the invariant fiber -/

namespace Langlands.Endoscopy.Generic
open UnitaryRegular QuasiSplitUnitary Tempered.TraceCartan HarmonicAnalysis UnitaryLowerRank

theorem unitaryOrbitOpen : UnitaryOrbitOpenStatement := by
  intro F _ _ _ _ _ a _ n G
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_complete F
  let := LocalField.FiniteExtension.normedField F (Extension a)
  let := LocalField.FiniteExtension.normedAlgebra F (Extension a)
  let : CompleteSpace (Extension a) := FiniteDimensional.complete F (Extension a)
  let : IsModuleTopology F (Extension a) := isModuleTopologyOfFiniteDimensional
  let : IsModuleTopology F (Mat a (n+1)) := isModuleTopology_matrix F _ _
  let := unitaryAdjoint a (n+1)
  refine regularFiber F G (lieSpace a (n+1)) (sigma a (n+1)) (J a (n+1)) n
    (gram_unit a _) (continuous_of_linearMap' (sigma a _)) Matrix.conjTranspose_one
    Matrix.conjTranspose_mul Matrix.conjTranspose_conjTranspose (gram_sign a _)
    (fun x => x.property) (Filter.Eventually.of_forall fun u => (unitary_mem a _ u).mpr)
    (fun _ _ => rfl) (by simp) ?_
  intro x hx
  simpa only [Fintype.card_fin] using NilpotentString.power hx

end Langlands.Endoscopy.Generic
