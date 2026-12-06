import Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsReduction
import Langlands.Global.AdelicTruncatedEisensteinFamilyRemainderPolyExpProof
import Langlands.Global.AdelicTruncatedEisensteinFamilyLocallyUniformL2Proof
import Langlands.Global.AdelicTruncatedEisensteinFamilyJointMeasurabilityProof

/-! # Lapid's Proposition 1 for holomorphic families, uniformly in the central parameter

The reduction `localTruncatedEisensteinFamilyUniformAsymptotics_of` turns the
polynomial-exponential remainder statement into the target. It is applied to the Library theorem
`localTruncatedEisensteinFamilyRemainderPolyExp`, to the compact-uniform `L²` bounds
`localTruncatedEisensteinFamilyLocallyUniformL2` and to the joint measurability
`localTruncatedEisensteinFamilyJointMeasurability` on the norm-one quotient. -/

set_option autoImplicit false

namespace Langlands.Global

/-- For one maximal compact subgroup `K` in good position: Lapid's Proposition 1 (formula (2)) for
holomorphic families of Eisenstein series induced from square-integrable forms, on a compact set
of pairs of full imaginary parameters with equal central components lying in `DE ∩ DM` and
`DE' ∩ DM'` (the domains of holomorphy of the Eisenstein combinations and of the coefficients of
the intertwined inducing vectors). Beyond a cone threshold both truncations are square integrable
at every pair, and the exponential bound on `J(T) - M(T)` holds, with common constants, at every
pair where all denominators of the main term are nonzero. In addition, for a compact set `C` of
coordinates with `i e(x) ∈ DE` on `C` and every sufficiently regular `T`, the truncations are
jointly almost everywhere strongly measurable for Lebesgue measure on `C` times the quotient
measure on `G(F) \ G(𝔸)¹`, with a squared `L²` bound uniform on `C`. -/
theorem localTruncatedEisensteinFamilyUniformAsymptotics :
    LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement :=
  localTruncatedEisensteinFamilyUniformAsymptotics_of localTruncatedEisensteinFamilyRemainderPolyExp
    localTruncatedEisensteinFamilyLocallyUniformL2 localTruncatedEisensteinFamilyJointMeasurability

end Langlands.Global
