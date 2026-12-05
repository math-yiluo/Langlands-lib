import Langlands.AbelianScheme.ComplexAmpleWeilFormReduction
import Langlands.AbelianScheme.ComplexAppellHumbertProof
import Langlands.AbelianScheme.ComplexAppellHumbertWeil
import Langlands.AbelianScheme.ComplexAppellHumbertAmplePositiveProof

/-! # Ample line bundles on complex abelian schemes have positive Riemann Weil forms -/

set_option autoImplicit false

namespace Langlands.AbelianScheme

/-- **Ample line bundles have positive Riemann Weil forms.** For an ample line
bundle on a complex abelian scheme, the finite Weil values of its Mumford
homomorphism are computed, with one uniform sign, by a positive Riemann form on
the period lattice. This combines Appell–Humbert existence, the Weil formula of
Mumford §24, Theorem 1, and the positivity of the Hermitian form of an ample
line bundle through `complexAmpleWeilForm_of_appellHumbert`. -/
theorem complexAmpleWeilForm : ComplexAmpleWeilFormStatement :=
  complexAmpleWeilForm_of_appellHumbert complexAppellHumbertExistence
    complexAppellHumbertWeil ComplexAppellHumbert.complexAppellHumbertAmplePositive

end Langlands.AbelianScheme
