# A flat family of `GL_r(ℂ)` supported in the open Bruhat cell

The module `Langlands.Covering.KazhdanPatterson.KPComplexOpenCellSection` (namespace
`Langlands.KazhdanPatterson.KPComplexOpenCell`) constructs, for `k ∈ ℤ^r`, thresholds
`ε : Fin r → ℝ` and a real function `φ` of the coordinates of the upper unipotent group `N`, a
family `s ↦ openCellSection k ε φ s` of functions on `GL_r(ℂ)`. It proves that for positive
thresholds and smooth `φ` the family is flat in the sense of `IsKPComplexFlatFamily` from
`Langlands.Covering.KazhdanPatterson.KPComplexJacquetFunctionalEquationStatement`: each `F_s` lies
in the principal series `principalSeries ℂ r (kpComplexCharacterFamily k s)`, and its restriction
to `U(r)` does not depend on `s`. The module
`Langlands.Covering.KazhdanPatterson.KPComplexOpenCellJacquet` evaluates the family at the points
`w₀⁻¹ n` of the Jacquet integral.

The family is the standard device of a section supported in the open Bruhat cell `B w₀⁻¹ N`,
whose restriction to that cell is a cutoff function of the `N`-coordinate. The construction here
uses no decomposition of the group: everything is written with minors and Gram determinants of the
lower rows of a matrix.

## Minors and coordinates

For a complex `r × r` matrix `y` and `m < r`:

- `tailMinorWith m c y` is the minor of the rows `m, …, r - 1` in the columns `c`, and
  `tailMinor m y` the one in the first `r - m` columns (`firstCols m`). Left multiplication by an
  upper triangular matrix `b` multiplies `tailMinorWith m c y` by `∏_{j ≥ m} b_{jj}`
  (`tailMinorWith_upper_mul`); for `b = diag(a) · u` with `u` upper unipotent this factor is
  `∏_{j ≥ m} a_j` (`tailMinorWith_borel_mul`). Right multiplication by an upper unipotent matrix
  `n` also leaves `tailMinor m y` unchanged, because the first `r - m` columns of `y n` are those of
  `y` times the leading `(r - m) × (r - m)` block of `n`, which has determinant `1`; the module
  neither uses nor proves this.
- `gramMinor m y`, from `Langlands.Representation.Archimedean.ComplexDuality.GramWeight`, is the
  Gram determinant of the rows `m, …, r - 1`. It is positive on `GL_r(ℂ)`, is multiplied by
  `∏_{j ≥ m} |a_j|²` under left multiplication by `b`, and equals `1` on `U(r)`
  (`gramMinor_unitary`).
- `IsCell y` says that all minors `tailMinor m y`, `m < r`, are nonzero; this set is open
  (`isOpen_isCell`) and stable under left multiplication by the Borel subgroup
  (`isCell_borel_mul_iff`). It is the open cell `B w₀⁻¹ N`.
- `cellCoord y` is indexed by the inversion roots of the reversal permutation `Fin.revPerm`, that
  is by the pairs `a < b`. Its entry at `(a, b)` is the ratio of the minor of the last `a + 1`
  rows in the columns `0, …, a - 1, b` (`coordCols a b`) to the minor in the columns `0, …, a`.
  By Cramer's rule these are the entries of `n` when `y = b w₀⁻¹ n`;
  `cellCoord_jacquetPoint` in `Langlands.Covering.KazhdanPatterson.KPComplexOpenCellJacquet`
  checks this on the points `w₀⁻¹ n(x)`. They are invariant under left multiplication by the Borel subgroup
  (`cellCoord_borel_mul`).

From these the module builds three ratios:

- `rowRatio i = tailMinor i / tailMinor (i + 1)` (`Qᵢ`), multiplied by `a_i` under `b`
  (`rowRatio_borel_mul`);
- `gramRatio i = gramMinor i / gramMinor (i + 1)` (`Hᵢ`), multiplied by `|a_i|²`
  (`gramRatio_borel_mul`), positive (`gramRatio_pos`) and equal to `1` on `U(r)`
  (`gramRatio_unitary`);
- `cellRatio m = |tailMinor m|² / gramMinor m`, invariant under the Borel subgroup
  (`cellRatio_borel_mul`). On invertible matrices, where `gramMinor m > 0`, it vanishes exactly
  when `tailMinor m` does, so at each invertible matrix outside the open cell at least one
  `cellRatio m` vanishes.

## The family

With `phase z = z / |z|` and `rhoShift r i = (r - 1)/2 - i`:

- `covariantFactor k s y = ∏ᵢ phase(Qᵢ(y))^{kᵢ} · Hᵢ(y)^{sᵢ + (r-1)/2 - i}`;
- `cutoff ε φ y = ∏_m smoothTransition(cellRatio m y - ε_m) · φ(cellCoord y)`, with Mathlib's
  `Real.smoothTransition`;
- `sectionMatrix k ε φ s y` is `cutoff ε φ y · covariantFactor k s y` when `IsCell y`, and `0`
  otherwise; `openCellSection k ε φ s` is its restriction to `GL_r(ℂ)`.

## Results

- `contDiffAt_sectionMatrix`: for `ε_m > 0` and smooth `φ`, `sectionMatrix k ε φ s` is real
  smooth at every invertible matrix. On the open cell every factor is smooth (the helpers
  `contDiffAt_zpow_complex`, `contDiffAt_ofReal_cpow` and `contDiffAt_phase` handle powers of
  nonvanishing functions). At an invertible matrix outside the open cell some `cellRatio m`
  vanishes, so by continuity it stays below `ε_m` nearby, the factor
  `smoothTransition(cellRatio m - ε_m)` is `0` there, and the function vanishes on a neighbourhood.
- `sectionMatrix_borel_mul`:
  `F_s(diag(a) u g) = principalSeriesCharacter ℂ r (kpComplexCharacterFamily k s) a · F_s(g)`,
  the covariance required by `principalSeries`, where the `i`-th character is
  `kpComplexCharacter (k i) (s i)` (`kpComplexCharacterFamily_apply`). On the open cell it follows
  from the transformation rules of `Qᵢ` and `Hᵢ` (`covariantFactor_borel_mul`; the shift
  `rhoShift r i` produces the square root of the modulus character) and the invariance of the
  cutoff; off the open cell both sides are `0`, since the open cell is stable under the Borel
  subgroup.
- `openCellSection_mem`: `openCellSection k ε φ s ∈ principalSeries ℂ r (kpComplexCharacterFamily k s)`;
  smoothness on the group comes from smoothness on matrices by
  `Langlands.Archimedean.contMDiff_of_contDiffOn`.
- `openCellSection_unitary`: on `U(r)` every `Hᵢ` equals `1`, so the value does not depend on `s`.
- `isKPComplexFlatFamily_openCellSection`: for `ε_m > 0` and smooth `φ` the family is flat.
