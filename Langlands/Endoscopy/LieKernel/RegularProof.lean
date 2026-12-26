import Langlands.Endoscopy.LieKernel.RegularLocusProof
import Langlands.Endoscopy.LieKernel.RegularNormalization
import Langlands.Endoscopy.LieKernel.AmbientExponentialProof
import Langlands.Endoscopy.LieKernel.OrbitMeasuresProof

/-! # Regular semisimple points and the coherent centralizer scales -/

namespace Langlands.Endoscopy.LieKernel

universe u

namespace RegularProof

/-- The regular locus is open and conull with local conjugacy, and the coherent normalization
factors exist, are unique, and are conjugation invariant and locally constant on it. -/
theorem regular : RegularStatement.{u} :=
  ⟨RegularLocusProof.regularLocus,
    RegularNormalization.normalization_of_inputs RegularLocusProof.regularLocus
      ambientExponentialExists orbitMeasures⟩

end RegularProof

end Langlands.Endoscopy.LieKernel
