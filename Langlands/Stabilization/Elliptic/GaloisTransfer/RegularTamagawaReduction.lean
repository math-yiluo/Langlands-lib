import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTamagawa

/-! # The Tamagawa form of regular stabilization from its three inputs -/

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

/-- The comparison of transported centralizer measures and orbital integrals, the
coefficient formula of §9.4 of Kottwitz (1986) and the unstarred regular identity of
§9.6 imply that identity with ordinary orbital integrals under Ono's evaluation and
with the ambient covolumes substituted under the volume equalities for `G` and `H`. -/
def RegularTamagawaReductionStatement : Prop :=
  Elliptic.RegularOrbitalDataStatement → GaloisTransfer.RegularCoefficientStatement →
  GaloisTransfer.RegularStabilizationStatement → GaloisTransfer.RegularTamagawaStatement

end Langlands.Stabilization.Elliptic.GaloisTransfer
