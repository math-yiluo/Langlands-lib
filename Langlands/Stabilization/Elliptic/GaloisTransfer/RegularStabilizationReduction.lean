import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularStabilization

/-! # Regular elliptic stabilization from the expansion, Lemma 9.7 and the coefficient -/

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

/-- The comparison with the quasi-split inner form, the regular κ-expansion (9.6.5),
existence and multiplicity in Lemma 9.7 and the coefficient formula of §9.4 of
Kottwitz (1986) imply the unstarred regular identity of §9.6 with both finite supports. -/
def RegularStabilizationReductionStatement : Prop :=
  Elliptic.RegularInnerFormStatement → Elliptic.RegularExpansionStatement →
  GaloisTransfer.EndoscopicPairExistenceStatement →
  GaloisTransfer.EndoscopicPairCorrespondenceStatement →
  GaloisTransfer.RegularCoefficientStatement → GaloisTransfer.RegularStabilizationStatement

end Langlands.Stabilization.Elliptic.GaloisTransfer
