import Langlands.Global.AdelicTruncatedEisensteinUniformAsymptoticsReduction
import Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsProof

/-! # Lapid's Proposition 1 for holomorphic families, with Arthur's projection property

The reduction `localTruncatedEisensteinFamilyUniformInnerProduct_of_asymptotics` derives
`LocalTruncatedEisensteinFamilyUniformInnerProductStatement` from
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`. It is applied to the Library theorem
`localTruncatedEisensteinFamilyUniformAsymptotics`. -/

set_option autoImplicit false

namespace Langlands.Global

/-- For one maximal compact subgroup `K` of `G(𝔸)` in good position: the truncation operators
with respect to `K` extend to orthogonal projections on `L²` for sufficiently regular `T`
(Arthur 2005, Proposition 13.1); Lapid's Proposition 1 (formula (2)) holds for holomorphic
families of Eisenstein series induced from square-integrable forms, on compact sets of pairs of
full imaginary parameters with equal central components and with common constants; and the
truncated holomorphic families are jointly almost everywhere strongly measurable with a squared
`L²` bound uniform on compact sets of coordinates in their domain of holomorphy. -/
theorem localTruncatedEisensteinFamilyUniformInnerProduct :
    LocalTruncatedEisensteinFamilyUniformInnerProductStatement :=
  localTruncatedEisensteinFamilyUniformInnerProduct_of_asymptotics
    localTruncatedEisensteinFamilyUniformAsymptotics

end Langlands.Global
