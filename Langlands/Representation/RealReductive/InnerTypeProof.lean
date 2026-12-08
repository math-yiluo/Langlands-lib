import Langlands.Representation.RealReductive.InnerTypeConnectedProof
import Langlands.Representation.RealReductive.InnerTypeEnvelopingCenterProof
import Langlands.Representation.RealReductive.InnerTypeLieCenterProof

/-! # Inner type and connected real points -/

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive

/-- Inner type fixes the two centers, and connected real points give inner type. -/
theorem innerType : InnerTypeStatement.{u, v} :=
  ⟨innerTypeLieCenter, innerTypeEnvelopingCenter, connectedRealPointsInnerType⟩

end Langlands.RealReductive
