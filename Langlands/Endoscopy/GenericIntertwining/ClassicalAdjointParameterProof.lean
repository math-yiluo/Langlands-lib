import Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointTriangular

/-! # Proof of the archimedean classical adjoint parameter statement -/

namespace Langlands.Endoscopy.GenericIntertwining

/-- The adjoint representation of a continuous Levi cocycle of a classical
dual group gives a classical matrix model at every `w`, with the torus and semisimplicity
properties of `ClassicalAdjointParameterStatement`. -/
theorem classicalAdjointParameter : ClassicalAdjointParameterStatement :=
  ClassicalAdjoint.classicalAdjointParameter_of_triangularizable fun L _ =>
    ClassicalAdjoint.triangularizable L

end Langlands.Endoscopy.GenericIntertwining
