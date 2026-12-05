import Langlands.Global.AdelicEisensteinRegularizedPairingDefinedReduction
import Langlands.Global.AdelicEisensteinRegularizedPairingValueVanishingReduction
import Langlands.Global.AdelicRelativeEisensteinGenericAffineLabelsProof
import Langlands.Global.AdelicRelativeEisensteinExponentGeneralPositionReduction
import Langlands.Global.AdelicRelativeTruncatedInnerProductPolyExpProof
import Langlands.Global.AdelicLeviRegularizedPairingCentreAdjointProof

/-! # Lapid's Proposition 5 on Levi subgroups

For two relative Eisenstein series induced from square-integrable forms, at least one of them from
a proper parabolic of the Levi, the regularized Levi integral is defined at `ω = 0` and vanishes at
imaginary parameter pairs in the holomorphy domains of the supplied continuations and in general
position (Lapid 2011, §6, Proposition 5, p. 323, on the Levi `M_Q`; Lapid states it for generic
complex parameters).

* `eisensteinRegularizedPairingVanishing_of_polyExp_of_centreAdjoint`: formula (11) on the Levi
  quotients and adjointness of the Levi centre for the regularized Levi integral imply the
  proposition.
* `eisensteinRegularizedPairingVanishing`: the proposition
  `EisensteinRegularizedPairingVanishingStatement`. -/

set_option autoImplicit false

namespace Langlands.Global

/-- Formula (11) on the Levi quotients and adjointness of the Levi centre for the regularized
Levi integral imply Lapid's Proposition 5 for relative Eisenstein series induced from
square-integrable forms. -/
theorem eisensteinRegularizedPairingVanishing_of_polyExp_of_centreAdjoint
    (h11 : RelativeTruncatedInnerProductPolyExpStatement)
    (hAdj : LeviRegularizedPairingCentreAdjointStatement) :
    EisensteinRegularizedPairingVanishingStatement := by
  have hGP := relativeEisensteinExponentGeneralPosition_of_genericAffineLabels
    relativeEisensteinGenericAffineLabels
  exact eisensteinRegularizedPairingVanishing_of_defined_of_valueVanishing
    (eisensteinRegularizedPairingDefined_of_exponentGeneralPosition h11 hGP)
    (eisensteinRegularizedPairingValueVanishing_of_exponentGeneralPosition_of_adjoint hGP hAdj)

/-- **Lapid 2011, Proposition 5 on Levi subgroups.** The regularized Levi integral of two relative
Eisenstein series induced from square-integrable forms, at least one of them from a proper
parabolic of the Levi, is defined at `ω = 0` and vanishes at imaginary parameter pairs that lie in
the holomorphy domains of the supplied continuations and off an exceptional set whose trace on the
locus of equal ambient central parameters is closed with empty relative interior, above a
truncation threshold that is uniform on compact parameter sets. -/
theorem eisensteinRegularizedPairingVanishing : EisensteinRegularizedPairingVanishingStatement :=
  eisensteinRegularizedPairingVanishing_of_polyExp_of_centreAdjoint
    relativeTruncatedInnerProductPolyExp leviRegularizedPairingCentreAdjoint

end Langlands.Global
