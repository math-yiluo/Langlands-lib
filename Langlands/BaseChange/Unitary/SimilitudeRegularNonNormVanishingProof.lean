import Langlands.BaseChange.Unitary.SimilitudeChartSatakeInjectivityProof
import Langlands.BaseChange.Unitary.SimilitudeRegularNonNormVanishing.OrbitalVanishing

/-! # Vanishing of regular elliptic stable sums off the norms -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

universe u v z w a b r

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n)

/-- Norm-trivial characters fix a spherical norm pair on the base, and the base stable
orbital sum vanishes at regular elliptic elements off the norms. -/
theorem unramifiedSimilitudeRegularNonNormVanishing :
    UnramifiedSimilitudeRegularNonNormVanishing D :=
  unramifiedSimilitudeRegularNonNormVanishing_of_productSatakeInjectivity D
    D.singletonSatakeChart.productSatakeInjectivity

end Langlands.BaseChange.Unitary
