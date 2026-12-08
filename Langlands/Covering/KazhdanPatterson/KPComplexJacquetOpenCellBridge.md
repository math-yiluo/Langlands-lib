# The Kazhdan–Patterson Jacquet integral of `GL_r(ℂ)` as an open-cell integral

The module `KPComplexJacquetFunctionalEquationStatement` writes the Jacquet integral of the
principal series of `GL_r(ℂ)` in the conventions of Kazhdan–Patterson, *Metaplectic forms*
(Publ. Math. IHÉS 59, 1984), §I.6: characters `χᵢ(z) = (z/|z|)^{kᵢ} |z|_ℂ^{sᵢ}` with
`|z|_ℂ = |z|²`, the dominant region `Re sᵢ > Re sⱼ` for `i < j`, and the integral
`∫_N ē(∑ᵢ n_{i,i+1}) f(w₀⁻¹ n) dn` over the coordinates of the unipotent radical `N = N*(w₀)`, with
`e(z) = exp(2πi(z + z̄))` and the measure `|dz ∧ dz̄|` on each coordinate. The complex Jacquet
theory in `Langlands.Global.RankinSelberg` uses the complex standard modules
`complexStandardModule r L` of character lists `L`, the strict chamber `chamber r`, and the
open-cell integral `openCellIntegral a dn f g = ∫_N f(w₀ n g) ψ_a(∑ᵢ n_{i,i+1}) dn`. This module
proves that the two sets of conventions describe the same objects. All statements are elementary
comparisons of definitions; none is a result from the literature.

## Characters

`kpExponent s` and `kpWeight k` extend the exponents `sᵢ` and weights `kᵢ`, indexed by `Fin r`, to
sequences indexed by `ℕ`, with value `0` from `r` on.

- `kpComplexCharacter_phaseUnit`: on the unit circle the character `kpComplexCharacter k s` is
  `u ↦ u^k`.
- `kpComplexCharacterFamily_isPhasePower`: the family `kpComplexCharacterFamily k s` is of the form
  `IsPhasePower` with exponents `kpExponent s`: each character is its restriction to the circle
  times `|z|²^{sᵢ}`, takes the value `1` at `1`, and has modulus one on the circle.
- `kpComplexCharacterFamily_phaseUnit`: on the circle the `l`-th character is `u ↦ u^{kpWeight k l}`.
- `characterList_eq_ofFn`: the character list `characterList k s` used by the complex compact
  profile families is the list of `characterOfParams (kᵢ) (sᵢ)`.
- `complexPositionCharacter_characterList`: the character of that list at position `j` is the
  Kazhdan–Patterson character `χ_j`.

## Principal series and `K`-finite vectors

- `principalSeries_kpComplexCharacterFamily`: the principal series
  `principalSeries ℂ r (kpComplexCharacterFamily k s)` equals the complex standard module
  `complexStandardModule r (characterList k s)`.
- `kFiniteFunctions_kpComplexCharacterFamily`: its `U(r)`-finite functions are
  `Automorphic.complexStandardKFinite r (characterList k s)`.

## Dominant region and chamber

- `mem_kpComplexDominantRegion_iff_chamber`: for `r + 1` exponents, `s` is in the Kazhdan–Patterson
  dominant region exactly when `Re s_{i+1} < Re s_i` for all adjacent pairs, which is membership in
  `chamber r`. The proof deduces the inequality for all `i < j` from the adjacent ones by induction
  on the gap `j - i`.
- `isStrictlyDominant_kpExponent`: for `s` in the dominant region, the extended exponent sequence
  `kpExponent s` is strictly dominant in the sense of `ComplexPartialJacquet.IsStrictlyDominant`
  up to index `r`.

## The coordinates of the unipotent radical

- `isInversionRoot_revPerm`: a pair `(i, j)` is an inversion root of the reversal permutation
  `Fin.revPerm` exactly when `i < j`; `revInversionRootEquiv n` is the resulting identification of
  the inversion roots with the strictly upper pairs `UpperEntryPair n`.
- `revUnipotent n` sends a coordinate vector indexed by the inversion roots of the reversal to the
  upper unipotent matrix with these entries (the inverse of the inversion coordinates), and
  `revUnipotent_eq` writes it as the inverse of the entry coordinates `upperEntryCoordinates`
  composed with the reindexing by `revInversionRootEquiv n`.
- `measurePreserving_revUnipotent`: `revUnipotent n` carries the product measure
  `kpComplexCoordinateMeasure` to the entry-product Haar measure
  `entryHaar complexStandardMeasure n` on the upper unipotent group, because both are products of
  `complexStandardMeasure` over the same index set, transported by a reindexing and by the
  measurable equivalence of entry coordinates. `measurableEmbedding_revUnipotent` records that the
  map is a measurable embedding.
- `sum_adjacent_revUnipotent`: the sum of the coordinates at the adjacent roots `(i, i+1)` is the
  sum of the superdiagonal entries of the matrix `revUnipotent (r + 1) x`.

## The Jacquet integral

`kpComplexCoordinateJacquetIntegral_eq_openCellIntegral`: for every function `f` on `GL_{r+1}(ℂ)`,

`kpComplexCoordinateJacquetIntegral f = openCellIntegral (-1) (entryHaar complexStandardMeasure (r + 1)) f 1`.

The proof changes variables along the measure-preserving map `revUnipotent (r + 1)`. The conjugate
`ē(x)` of the standard character is the character `ψ_{-1}(x) = e(-x)` used by
`complexWhittakerCharacter (-1)` (by
`Langlands.RankinSelberg.UnitaryAdditiveCharacter.scale_neg_one_complex`), its argument is the sum of
the superdiagonal entries by `sum_adjacent_revUnipotent`, and the inverse of the permutation matrix of the reversal
is the long Weyl element `weylLong (r + 1) ℂ`. Since the identity holds for every function, it holds whether or not either integral
converges.

`kpComplexCoordinateJacquetIntegrand_eq` records the pointwise form of this identity: the
Kazhdan–Patterson integrand at the coordinates `x` is the open-cell integrand at the matrix
`revUnipotent (r + 1) x`. `integrable_kpComplexCoordinateJacquetIntegrand_iff` transfers
integrability along the same measure-preserving embedding.

## Absolute convergence at dominant exponents

- `integrable_openCellIntegrand_of_borelCovariance`: for a continuous `f` with the upper-Borel
  covariance of a phase-power character family whose exponents are strictly dominant, the
  open-cell integrand `u ↦ f(w₀ u) ψ_{-1}(u)` is integrable. It is dominated by `|f(w₀ u)|`, which
  is integrable by `ComplexJacquetChamberConvergence.integrable_openCell_of_borelCovariance`, since
  the generic character has modulus one.
- `integrable_kpComplexCoordinateJacquetIntegrand`: under the same hypotheses the
  Kazhdan–Patterson integrand is integrable for `kpComplexCoordinateMeasure`.
