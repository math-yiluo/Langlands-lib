# The section average on the torus preimage of the Kazhdan–Patterson cover

The module `Langlands.Covering.KazhdanPatterson.KPSectionAverageTorus` collects the facts about
the preimage of the diagonal torus that the section average `kpSectionAverage` of
`Langlands.Covering.KazhdanPatterson.KPAdelicTorusInduction` needs when it is applied to the
sections `𝓕₀(ω)` (`kpEisensteinSections`) of the Eisenstein series of Kazhdan and Patterson
(*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.1, pp. 107–109). It imports
`Langlands.Covering.KazhdanPatterson.KPSectionAverageBasics`, whose factor
`kpSectionFactor p H hB χ h = χ(h) δ_B^{1/2}(h)` it uses. All declarations are in the namespace
`Langlands.KazhdanPatterson`.

## The modulus on the torus preimage

Here `E` is a group with a homomorphism `p : E →* AdelicGL K r`, `K` a number field.

- `borelHalfModulus_eq_one_of_map_eq_rational` (theorem): at an element of `borelPreimage p` whose
  image is the rational diagonal matrix `diag(t)`, `t : Fin r → Kˣ`, the value of
  `δ_B^{1/2}` (`borelHalfModulus p`) is `1`. The image is the adelic diagonal matrix of principal
  ideles (`adelicGL_rational_diagonalMatrixUnits`), `δ_B^{1/2}` is `∏_i |t_i|^{ρ_i}` there
  (`borelHalfModulus_of_map_eq_diagonal`), and every principal idele has absolute value `1`
  (`IdeleAbsoluteValue.full_diagonalUnits`, the product formula).
- `borelTorusEntries hH h`, for a subgroup `H ≤ borelTorusPreimage p`: a choice of the diagonal
  idele entries of `p h`; `map_eq_diagonal_borelTorusEntries` states that `p h` is the diagonal
  matrix with these entries.
- `continuous_borelTorusEntries` (theorem): when `E` is a topological group and `p` is
  continuous, each entry is continuous on `H` for the topology of the ideles as units of the
  adeles. The entry and its inverse are the diagonal entries of `p h` and `(p h)⁻¹`.
- `continuous_borelHalfModulus_of_le_borelTorusPreimage` (theorem): under the same hypotheses,
  `h ↦ δ_B^{1/2}(h)` is continuous on every subgroup `H` of the preimage of the diagonal torus
  that lies in `borelPreimage p`. It equals `∏_i |t_i(h)|^{ρ_i}`, a product of continuous
  functions, since the idele absolute value is continuous.

## Conjugation of the unipotent lifts

- `blockDiagonalConj hab t`, for `a + b = r` and `t : Fin r → Ideles K`: the endomorphism
  `X ↦ D X D⁻¹`, `D = diag(t)`, of the block unipotent radical `AdelicBlockUnipotent K a b`; it
  multiplies the entry `(i, j)` by `t_i t_j⁻¹`, the row index `i` and the column index `j` read
  in the consecutive numbering of `Fin r` (`finSumFinEquiv` followed by `finCongr hab`).
- `diagonal_inv_mul_blockUnipotent_mul` (theorem): `D⁻¹ · u(D X D⁻¹) · D = u(X)` for the block
  unipotent matrix `u(X)` (`blockUnipotent`). The proof compares entries after the reindexing:
  the diagonal blocks are the identity, the lower left block is zero, and the upper right entry
  is `t_i⁻¹ (t_i X_{ij} t_j⁻¹) t_j = X_{ij}`.
- `UnipotentLiftFamily.mul_lift_mul_inv` (theorem): if the kernel of `p` is central and killed by
  a positive integer `n`, and `p m = diag(t)`, then `m U(X) m⁻¹ = U(D X D⁻¹)` for the lift `U` of
  the block unipotent radical of shape `(a, b)` in a `UnipotentLiftFamily`. Both
  `X ↦ m⁻¹ U(D X D⁻¹) m` and `U` are homomorphisms lifting the radical (by the previous theorem),
  and such lifts are unique (`IsUnipotentLift.unique`).

## The subgroup `H*_k H̃_{n,𝔸} Z̃_𝔸`

Here `D` is a restricted-product cocycle over the tame linear level of `K`, as in
`Langlands.Covering.KazhdanPatterson.KPEisensteinSeries`, and
`σ : RationalGL K r →* D.cocycle.Extension` lifts the rational embedding (`hσ`).

- `conj_mem_kpPowerCenterPreimage` (theorem): conjugation by an element of `H̃_𝔸`
  (`kpAdelicTorusPreimage D`) preserves `H̃_{n,𝔸} Z̃_𝔸` (`kpPowerCenterPreimage D c`), because the
  diagonal matrices commute and `H̃_{n,𝔸} Z̃_𝔸` is the preimage of its image.
- `rational_mem_kpAdelicTorusPreimage` (theorem): `σ(diag(t)) ∈ H̃_𝔸` for `t : Fin r → Kˣ`.
- `exists_eq_mul_of_mem_kpRationalPowerCenterSubgroup` (theorem): every element of
  `kpRationalPowerCenterSubgroup D c σ` (`H*_k H̃_{n,𝔸} Z̃_𝔸`) is a product `σ(diag(t)) m` with `t`
  rational and `m ∈ H̃_{n,𝔸} Z̃_𝔸`. Such products form a subgroup, by the previous two theorems,
  and it contains both generating subgroups.

## The law of the sections under `H*_k H̃_{n,𝔸} Z̃_𝔸`

A section `f ∈ 𝓕₀(ω)` satisfies `f(m e) = ω(m) δ_B^{1/2}(m) f(e)` for `m ∈ H̃_{n,𝔸} Z̃_𝔸` and
`f(σ(diag(t)) e) = f(e)` for `t : Fin r → Kˣ` (`rationalTorusInvariantFunctions`).

- `kpEisensteinSections_mul_of_mem` (theorem): let `Hs` be a subgroup of the preimage of the Borel
  subgroup containing `H̃_{n,𝔸} Z̃_𝔸`, and `χ` a character of `Hs` equal to `ω` on
  `H̃_{n,𝔸} Z̃_𝔸` and equal to `1` at the elements `σ(diag(t))`, `t` rational. Then
  `f(s e) = χ(s) δ_B^{1/2}(s) f(e)` for `f ∈ 𝓕₀(ω)` and `s ∈ Hs ∩ H*_k H̃_{n,𝔸} Z̃_𝔸`.
- `kp_mul_of_mem_rationalPowerCenterSubgroup` (theorem): the preceding law holds for any
  rational-torus invariant function with the inducing law on the power center. Write
  `s = σ(diag(t)) m` with `t` rational and use triviality of `χ` and `δ_B^{1/2}` at `σ(diag(t))`.
- `kpEisensteinSections_mul_of_mem_star` (theorem): the case `Hs = H̃_{*,𝔸}` with `χ = ω_*` a
  character as in `IsKPStarCharacter`.
- `kpEisensteinSections_mul_of_mem_rational` (theorem): the case `Hs = H*_k H̃_{n,𝔸} Z̃_𝔸` with
  `χ = ω₀` the extension of `ω` trivial on `H*_k` (`IsKPRationalExtension`).

These are the hypotheses on `f` of `kpSectionAverageIntegrand_mk` and `kpSectionAverage_mul_left`
in `Langlands.Covering.KazhdanPatterson.KPSectionAverageBasics`.
