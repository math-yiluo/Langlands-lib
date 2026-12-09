# Continuity of the coefficient function

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.CoefficientContinuity`.

- `LeviTensor.CompactFactor.continuous_part`, `LeviTensor.CompactFactor.continuous_leviPart`: the
  factor `κ(z) ∈ K` and the Levi part `m(z)` of a smooth Iwasawa factor are continuous. The
  matrix entries are smooth on the invertible matrices (the field
  `LeviTensor.CompactFactor.contDiffOn` and `LeviTensor.CompactFactor.contDiffOn_leviMatrix`,
  module `LeviIwasawa`), and `GL_n(F)` carries the topology induced by the matrices
  (`Langlands.RankinSelberg.isOpenEmbedding_generalLinear_val`, module
  `Langlands.Representation.RankinSelberg.LastRowCompactOrbitProof`).
- `continuous_blockNorm`, `continuous_inducingCharacter`: `m ↦ ‖det m_i‖^d` and the inducing
  characters are continuous on the block Levi (powers of positive reals).
- `continuous_leviOrbitFunctional`, `TensorDatum.continuous_eval`: for finite measures `μK i`
  on the compact blocks, the orbit functional of a family `Φ(x)` depending jointly continuously
  on `(x, m)`, for `x` in a first countable locally compact space, is continuous in `x`
  (`continuous_parametric_integral_of_continuous` over the compact Levi).
- `continuous_permutedLevi`, `continuous_coefficientFunction`: for finite measures `μK i` and
  continuous `f` and `g` the coefficient function is continuous. In its formula
  `χ_s(m(z)) ∑_a f(x_a κ(z)) conj((E a).eval (R(m(z)⁻¹)(gValue z)))` the function
  `(z, m) ↦ gValue z (m m(z)⁻¹) = χ'(σ(m m(z)⁻¹))⁻¹ g(ι'(σ(m m(z)⁻¹)) w z)` is jointly continuous.

Continuity gives the measurability of the coefficient function asked for by the exchange of the
radical integrals.
