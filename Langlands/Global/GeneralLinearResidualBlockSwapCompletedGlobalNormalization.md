# The completed normalization of the block-swap intertwining integral

In §III.1 of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989),
p. 650, the global intertwining operator `M(w, λ)` for the interchange of two cuspidal blocks is
written as `r(w, λ) N(w, λ)`. Here `r` is the normalizing scalar: a quotient of completed
Rankin–Selberg L-functions together with an epsilon factor. `N` is the normalized operator, which
on sections unramified outside a finite set `S` of places is the product of the local normalized
operators at the places of `S`. This module proves this identity for the interchange of the two
blocks of `GL_{r+1} × GL_{t+1}` inside `GL_{r+t+2}` over a number field `F` with compact adele
quotient. The identity holds as an equality of meromorphic germs on the line `z λ₁`, at every
standard compact point `g`.

The setting and notation are those of the modules
`GeneralLinearResidualBlockSwapGlobalNormalization` and
`GeneralLinearResidualBlockSwapGlobalNormalizedMeromorphy`: spectral presentations `D`, `Dd` of
the two cuspidal realizations `T`, `T'`, a presentation `P₂` paired with `D` in the partial pair
L-function, a finite set `S` of finite places, a finite pair factor choice `e` supplying the
local additive characters, self-dual measures, L-polynomials and epsilon factors at the places of
`S`, and the two-block archimedean representations `π i` at the infinite places `i`.

## The completed normalization

`blockSwapCompletedNormalizedValue M Λ E z` is `M z / rankOneNormalizingScalar Λ E z`. The
scalar `rankOneNormalizingScalar Λ E` (module `GeneralLinearResidualRankOneSign`) is the
meromorphic normal form of `s ↦ Λ s / (Λ (s + 1) * E s)`, for a completed pair L-function `Λ` and
an epsilon factor `E`. This is the quotient `M / r` of MW89 §III.1 on the line.

## Auxiliary results

- `meromorphic_blockSwapOmittedScalar hD hE`: for entire `Dn` and `E`, the omitted scalar
  `blockSwapOmittedScalar Dn E z = Dn (z + 1) / (Dn z * E z)` (module
  `GeneralLinearResidualBlockSwapCompletedNormalization`) is meromorphic. It is a quotient of
  analytic functions.
- `nonzeroMeromorphic_omittedPairDenominator c hS hS' dR dR' dC dC' hΛ hc hL`: if `Λ` is a
  meromorphic completed pair L-function of the pair data (`c.IsCompletedLFunction`) and `L` is a
  partial pair L-function of the same pair (`IsPartialPairLFunction`), then the product
  `omittedPairDenominator c S dR dR' dC dC'` of the denominators of the omitted local L-factors
  (archimedean and at the places of `S`) has a nonzero meromorphic germ at every point
  (`NonzeroMeromorphic`). The Library theorem `omittedPairDenominator_mul_meromorphicEq_partial`
  gives `Dn · Λ = L` as meromorphic germs. `L` is nonzero to the right of some line
  (`exists_partialBlockSwapScalar_eq_div`), so its germ is nonzero at one point, and hence at
  every point because `ℂ` is connected. A zero germ of `Dn` at some point would force a zero germ
  of `L` there.
- `blockSwapCompletedNormalizedValue_meromorphicEq_of_eq κ₀ hL hΛ hDn hDdiff hEdiff hE0 hMm hNm
  hDL hM hA`: the analytic step. Suppose that `M` is meromorphic, `Dn` is entire with nonzero
  germs, `E` is entire and nowhere zero, `Λ` is meromorphic, `Nf` is meromorphic, and
  `Dn Λ = L` as meromorphic germs. Suppose further that for `σ < Re z`,
  `M z = partialBlockSwapScalar X X' hS hS' z * κ₀ * A z` and
  `A z = blockSwapOmittedScalar Dn E z * Nf z`. Then
  `blockSwapCompletedNormalizedValue M Λ E` agrees with `z ↦ κ₀ * Nf z` as meromorphic germs
  (`MeromorphicEq`, equality on a punctured neighbourhood of every point). This is the Library
  theorem `blockSwapCompletedNormalization_meromorphicEq` applied with
  `R z = blockSwapOmittedScalar Dn E z * (κ₀ * Nf z)`.
- `meromorphic_blockSwapGlobalNormalizedValue_of_factorChoice`: the theorem
  `meromorphic_blockSwapGlobalNormalizedValue` (first conclusion), specialized to the local
  additive characters, measures, L-polynomials and epsilon factors of the factor choice `e`, the
  form in which `blockSwapArchimedeanIntegral_eq_omittedScalar_mul` supplies the finite normalized
  presentations `Q v`. The global normalized value is meromorphic in `s`.

## Main theorem

`blockSwapCompletedNormalizedValue_meromorphicEq` has the hypotheses of the theorem
`blockSwapArchimedeanIntegral_eq_omittedScalar_mul`:

- the local components of `Dd` at the places of `S` are irreducible and admissible;
- `φ` is a section (`IsSection T T' φ`) that is spherical outside `S`
  (`IsSphericalSectionOutside T T' S φ`);
- the measures `μS v` are the rectangular measures of `e.measure v` (`hμS`), and the joint flat
  factorization statement `JointBlockSwapFlatFactorizationStatement` holds (`hJ`);
- `P₀ i` and `P' i` are normalized presentations, at the standard real and complex pair blocks
  `dR`, `dC` with the units `aR`, `aC`, of the archimedean intertwining operators (`hP`).

In addition it assumes:

- `D`, `P₂` and `Dd` are unramified outside `S` (`hD`, `hP₂`, `hDd`);
- the permuted archimedean blocks are admissible `(𝔤, K)`-modules (`hadm`);
- `Λ` is meromorphic and is a completed pair L-function of the pair data of `e`, with the
  archimedean pair product of the blocks `dR v 0`, `dC v 0` and the duals of `dR v 1`, `dC v 1`
  (`hc`);
- `L` is a partial pair L-function of `D` and `P₂` (`hL`).

It concludes that there are finite normalized presentations `Q₀ v`, `Q v` at the places of `S`
with nonzero constants `cf v`, archimedean normalized presentations `P i` with positive constants
`κ i` relating `μ i` to the self-dual measures, and a real `a₁` such that all `Q v` and `P i` are
regular for `a₁ < Re s` (these are the data of `blockSwapArchimedeanIntegral_eq_omittedScalar_mul`).
Further there are a nonzero constant `κ₀ : ℝ≥0` and a real `σ` such that for every point `g` of
the standard compact subgroup `standardCompactPoints F N` (from `AdelicBlockEisensteinGeometry`)
there are flat data `(d, f_fin, Λf, f_inf)` and a function `M : ℂ → ℂ` with:

1. `M` is meromorphic on `ℂ`;
2. for `σ < Re z`, `M z` is the ordinary block-swap intertwining integral
   `blockSwapStandardIntegral F r t (blockSwapSchemeSection F r t φ) (z • lineParameter F r t) g`;
3. `blockSwapCompletedNormalizedValue M Λ E` agrees as meromorphic germs with
   `z ↦ κ₀ * blockSwapGlobalNormalizedValue e₀ e₁ D Dd S μS μ Q P cf κ z g' Λf f_fin f_inf`,
   where `E = completedPairEpsilonProduct e S …` is the epsilon product of the pair and `g'` is
   the image of `g` under `GeneralLinearGroupPoints.adelicHomeomorph F N`.

By the theorem `meromorphic_blockSwapGlobalNormalizedValue`, the right side of 3 is
holomorphic wherever all `Q v` and `P i` are regular. So 3 identifies the completed normalization
of the continued intertwining integral with a constant times the product of the local normalized
values, as in MW89 §III.1. The theorem does not identify the presentations `P i` with specific
real or complex pair blocks beyond the hypothesis `hP`.

### Proof

1. `blockSwapArchimedeanIntegral_eq_omittedScalar_mul` gives `Q₀`, `Q`, `cf`, `P`, `κ`, `a₁`
   with their certificates and regularity. For every `g'` integral outside `S` it gives flat data
   such that, for `a₁ < Re s` and an integrable twisted kernel, the archimedean block-swap
   integral is `blockSwapOmittedScalar Dn E s` times the global normalized value. Here
   `Dn = omittedPairDenominator …` and `E = completedPairEpsilonProduct …`.
2. `blockSwapStandardIntegral_eq_partialBlockSwapScalar_mul_archimedean` gives a nonzero
   `κ₀` and `σR` such that for `σR < Re z` the ordinary integral at a point integral outside `S`
   is `partialBlockSwapScalar D P₂ hD hP₂ z * κ₀` times the archimedean block-swap integral,
   given a measurable and integrable kernel.
3. `exists_integrable_blockSwapTwistedKernel` gives `σI` beyond which the twisted kernel is
   integrable at every standard compact point. The kernel is continuous
   (`continuous_blockSwapTwistedKernel`), hence measurable.
4. `exists_meromorphic_blockSwapStandardIntegral` gives `σM` and, for each standard compact `g`,
   a meromorphic `M` equal to the ordinary integral for `σM < Re z`.
5. Set `σ = max σM (max σR (max σI a₁))`. A standard compact point is integral at every finite
   place (`Oneplace.comp_mem_localIntegral_of_mem_standardCompact`), so steps 1 and 2 apply to
   `g'`. For `σ < Re z` this gives `M z = partialBlockSwapScalar … z * κ₀ * A z` and
   `A z = blockSwapOmittedScalar Dn E z * N z`, with `A` the archimedean integral and `N` the
   global normalized value.
6. `Dn` is entire (`analyticAt_omittedPairDenominator`) with nonzero germs
   (`nonzeroMeromorphic_omittedPairDenominator`). `E` is entire and nowhere zero
   (`analyticAt_and_ne_zero_completedPairEpsilonProduct`). `Dn Λ = L` as meromorphic germs
   (`omittedPairDenominator_mul_meromorphicEq_partial`). `N` is meromorphic
   (`meromorphic_blockSwapGlobalNormalizedValue_of_factorChoice`). Then
   `blockSwapCompletedNormalizedValue_meromorphicEq_of_eq` concludes.
