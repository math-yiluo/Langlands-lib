import Langlands.AbelianScheme.ComplexAmpleWeilFormProof
import Langlands.AbelianScheme.ComplexPolarizationRiemannReduction
import Langlands.AbelianScheme.ComplexRiemannFormRealizationProof

/-! # Complex polarizations and positive Riemann forms -/

namespace Langlands.AbelianScheme

/-- Polarizations on a complex abelian scheme correspond to positive integral
Riemann forms on its exponential kernel, with the prescribed finite Weil values. -/
theorem complexPolarizationRiemann : ComplexPolarizationRiemannStatement :=
  complexPolarizationRiemannReduction complexAmpleWeilForm complexRiemannFormRealization

end Langlands.AbelianScheme
