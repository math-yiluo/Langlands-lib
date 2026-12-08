import Langlands.Representation.RealReductive.Instances.GLRealConnectedRealPointsProof
import Langlands.Representation.RealReductive.Instances.GLComplexConnectedRealPointsProof
import Langlands.Representation.RealReductive.Instances.ClozelNoncompactUnitaryConnectedRealPointsProof
import Langlands.Representation.RealReductive.Instances.HarrisSimilitudeConnectedRealPointsProof

/-! # Connected real points for the real reductive group instances -/

namespace Langlands.RealReductive

universe u v w

/-- The general-linear, unitary, and Harris similitude instances have connected real points. -/
theorem instancesConnectedRealPoints : InstancesConnectedRealPointsStatement.{u, v, w} :=
  ⟨glRealConnectedRealPoints, glComplexConnectedRealPoints, unitaryGroupConnectedRealPoints,
    clozelNoncompactUnitaryConnectedRealPoints, harrisSimilitudeConnectedRealPoints.{u, v, w}⟩

end Langlands.RealReductive
