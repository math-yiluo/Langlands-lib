import Langlands.Representation.RealReductive.Instances.UnitaryConnectedRealPointsProof

/-! # Connected real points of the noncompact unitary instance -/

set_option autoImplicit false

namespace Langlands.RealReductive

/-- The noncompact unitary instance has connected real points in every rank. -/
theorem clozelNoncompactUnitaryConnectedRealPoints :
    ClozelNoncompactUnitaryConnectedRealPointsStatement :=
  fun n => unitaryGroupConnectedRealPoints n (n - 1)

end Langlands.RealReductive
