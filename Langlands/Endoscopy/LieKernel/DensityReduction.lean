import Langlands.Endoscopy.LieKernel.Density
import Langlands.Endoscopy.LieKernel.OrbitDensity
import Langlands.Endoscopy.LieKernel.Orbitals
import Langlands.Endoscopy.LieTrace.OrbitalHowe

/-! # Joint Fourier densities from the densities of single orbits -/

namespace Langlands.Endoscopy.LieKernel

universe u

/-- The Fourier densities of single regular orbital integrals, Howe finiteness for regular
orbital integrals, and the convergence, invariance, local constancy and boundedness of the
normalized orbital integrals together give the joint density of `DensityStatement`. -/
def DensityReductionStatement : Prop :=
  OrbitDensityStatement.{u} → LieTrace.OrbitalHoweStatement.{u} → OrbitalsStatement.{u} →
    DensityStatement.{u}

end Langlands.Endoscopy.LieKernel
