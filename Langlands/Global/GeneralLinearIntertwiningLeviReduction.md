# Levi reduction of `GL_n` intertwining integrals

## Statements

All groups are block unipotent subgroups of `GL_n` over a number field `F`, written
`blockUnipotent e` for a weight `e : Fin n → ℤ`: the invertible matrices that agree with the
identity at every position `(k, l)` with `e k ≤ e l`. The Levi part `leviUnipotent e m` is the
intersection of `blockUnipotent e` with the block Levi subgroup of a coarser weight `m`.

- `LeviReductionWeights e m v τ` is the proposition that `m` is coarser than `e`
  (`e k ≤ e l → m k ≤ m l`), and that for every position `(k, l)` with `e l < e k`,
  `v (τ⁻¹ k) ≤ v (τ⁻¹ l)` holds exactly when `m k ≤ m l`. In matrix terms: inside
  `blockUnipotent e`, the conjugate `τ U_v τ⁻¹` of the radical with weights `v` cuts out exactly
  `blockUnipotent m`.

- `mem_blockUnipotentSubgroup_comp_symm_iff`: under `LeviReductionWeights e m v τ`, an element of
  `blockUnipotentSubgroup A e` lies in `blockUnipotentSubgroup A (v ∘ τ⁻¹)` exactly when it lies
  in `blockUnipotentSubgroup A m`, for any commutative ring `A`.

- `conj_mem_blockUnipotentSubgroup_iff`: if the adelic point `wA` has matrix `permGL τ`, then
  `wA⁻¹ x wA` lies in the block unipotent group of `v` exactly when `x` lies in that of
  `v ∘ τ⁻¹`.

- `integral_stabilizerQuotient_eq_integral_levi`: let `V = blockUnipotent e`, let `S` be a
  subgroup of `GL_n(𝔸)` whose matrices are those of `blockUnipotentSubgroup v`, let `wA` have
  matrix `permGL τ`, and assume `LeviReductionWeights e m v τ`. For a continuous
  `ψ : GL_n(𝔸) → ℂ` with `ψ (wA s wA⁻¹ y) = ψ y` for `s ∈ S`,

  `∫_{(V(F) ∩ wA S wA⁻¹) \ V(𝔸)} ψ(v) dv = ∫_{(leviUnipotent e m)(𝔸)} ψ(x) dx`,

  where the left side is the quotient measure (`discreteQuotientMeasure`) of
  `normalizedHaarMeasure F GLG V` at the chosen representatives, and the right side uses
  `normalizedHaarMeasure` of the Levi part. Both Haar measures give their rational quotients mass
  one.

- `intertwiningIntegral_eq_integral_levi`: let `p : P → GL_n` be a closed immersion with
  `IsIwasawaCompact p K`, let the unipotent source radical `iU : U → P` have range
  `blockUnipotent v`, let the target radical `j : V → GL_n` have range `blockUnipotent e`, and let
  `w = permPoint τ`. Under `LeviReductionWeights e m v τ`, for every continuous `φ` that is left
  invariant under `U(𝔸)` (`IsLeftInvariantUnder F GLG (parabolicUnipotentImage F p iU) φ`),

  `hK.intertwiningIntegral iU j w φ λ g = ∫_{x ∈ (leviUnipotent e m)(𝔸)} φ_λ(w⁻¹ x g) dx`

  for the normalized Haar measure of the Levi part. The left side is the Library's intertwining
  integral over `(V(F) ∩ wU(𝔸)w⁻¹) \ V(𝔸)` (`AdelicIntertwiningOperator`).

## Proof

The matrix lemma compares the two vanishing conditions entry by entry: positions with
`e k ≤ e l` are fixed by membership in `blockUnipotent e`, and at the remaining positions the
weight condition says the two conditions agree. The conjugation lemma is
`permGL_symm_conj_mem_blockUnipotentSubgroup_iff`.

For the integral, `V(𝔸)` is the split semidirect product of the coarser radical
`N = blockUnipotent m` and the Levi part, through `normalInclusion`, `leviInclusion` and
`leviProjection` of `GeneralLinearBlockSemidirectPeriod`. By the two lemmas above, an element `x`
of `V(𝔸)` satisfies `wA⁻¹ x wA ∈ S` exactly when `leviProjection x = 1`. So the stabilizer
`V(F) ∩ wA S wA⁻¹` is the normal part `V(F) ∩ ker leviProjection`, and `ψ` is invariant under
left translation by `N(𝔸)`. The rational quotients of `blockUnipotent e` and `blockUnipotent m`
are compact (`blockUnipotentRationalQuotientCompactSpace`), and so is that of the Levi part
(`leviRationalQuotientCompactSpace`). With `normalizedHaarMeasure_eq_latticeNormalizedHaar`, the
statement becomes `LeftCosetSpace.Semidirect.normalQuotientIntegral` of
`LeftCosetSemidirectNormalQuotient`.

For the intertwining integral, the integrand at a representative is `ψ(v) = φ_λ(wA⁻¹ v g)` with
`wA` the adelic point of `permPoint τ`, whose matrix is `permGL τ`
(`pointsEquiv_constantPoint_permPoint`). The range condition on `iU` identifies
`parabolicUnipotentImage F p iU` with the block unipotent group of `v`. Left invariance of `ψ`
follows from the left `U(𝔸)`-invariance of `φ` and `IsIwasawaCompact.heightPower_unipotent_mul`.
Continuity comes from `IsIwasawaCompact.continuous_parameterTwist`.

## Origin

Mœglin and Waldspurger, *Spectral decomposition and Eisenstein series* (1995), II.1.6, printed
pp. 87–88, define the intertwining operator by the integral over
`(U'(k) ∩ wU(k)w⁻¹) \ U'(𝔸)`. The Remark there says it equals the integral over
`(U'(𝔸) ∩ wU(𝔸)w⁻¹) \ U'(𝔸)`, because `(U'(k) ∩ wU(k)w⁻¹) \ (U'(𝔸) ∩ wU(𝔸)w⁻¹)` has volume one.
The theorem `intertwiningIntegral_eq_integral_levi` is that Remark for block unipotent radicals of
`GL_n` when `U' ∩ wUw⁻¹` is itself a block unipotent radical `N`. The quotient
`N(𝔸) \ U'(𝔸)` is then identified with the Levi part of `U'`. Source
`moeglin-waldspurger-1995-spectral-decomposition`, chapter file
`06.1_pp_78_100_Definitions.pdf`.

The weight condition covers in particular the swap of two adjacent blocks of a block shape. There
`N` is the radical of the parabolic in which the two blocks are merged, and the Levi part is the
radical of a two-block parabolic in the merged block. Mœglin and Waldspurger, *Le spectre
résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), introduction, printed p. 606 (PDF p. 3), need the
intertwining operators of `GL(N)` along certain paths; along a path of adjacent block swaps, the
theorem reduces each step to an integral over the radical of a two-block parabolic. Source `moeglin-waldspurger-1989-residual-spectrum`, PDF SHA-256
`a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94` (printed page − 603 = PDF
page).
