import Langlands.Global.AdelicBruhatSummandConstantTermFibreProof
import Langlands.Global.AdelicEisensteinPartsBruhatIdentification
import Langlands.Global.AdelicEisensteinPartsRegularExpansionReduction

/-! # Regular expansions of the main part and remainder of Eisenstein constant terms

The Bruhat fibre formula and the identification of both parts with Bruhat sums discharge the
two premises of `eisensteinPartsRegularExpansionReduction`. -/

set_option autoImplicit false

namespace Langlands.Global

/-- For nested standard parabolics `R ⊆ Q`, the `R`-constant terms of Lapid's main part and
remainder have polynomial-orbit expansions on a common regular region. The affine label lists
come from the corresponding Bruhat cells and normalized source exponents. -/
theorem eisensteinPartsRegularExpansion : EisensteinPartsRegularExpansionStatement :=
  eisensteinPartsRegularExpansionReduction
    bruhatSummandConstantTermFibre.{0} eisensteinPartsBruhatIdentification

end Langlands.Global
