# The minimal parabolic modulus of `GL_n` on upper triangular matrices

Module `Langlands.BaseChange.GeneralLinearMinimalModulus`.

Let `F` be a nonarchimedean local field with normalized absolute value
`|·| = LocalField.residueNormalizedAbsoluteValue F`, let `𝔾 = GL_n` over `F` with diagonal torus
`iD`, and let `ν` be a cocharacter of the diagonal torus whose coordinates
(`GroupScheme.GeneralLinear.cocharacterCoordEquiv`) are strictly decreasing. For this `ν` the
minimal standard parabolic `P₀(F) = standardParabolicPoints iD ν ∅` and its radical
`U₀(F) = standardUnipotentPoints iD ν ∅` are the upper triangular and the upper unitriangular
groups. The module computes Waldspurger's modulus
`δ₀ = rationalMinimalModulus iD ν` (module
`Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeights`: the Haar modulus of the
conjugation action of `P₀(F)` on `U₀(F)`) explicitly: for `p ∈ P₀(F)` with diagonal entries
`t₀, …, t_{n-1}`,

  `δ₀(p) = ∏_{c < n} ∏_{i < c} |t_i| / |t_c|`.

This is the classical formula `δ₀(p) = ∏_{i < j} |t_i / t_j|`, the absolute value of the
determinant of `Ad(p)` on the Lie algebra of the upper unitriangular group. For `n = 2` and
`p = [[a, b], [0, d]]` it is `|a / d|`, the factor by which `x ↦ a x / d` scales the upper right
entry.

Throughout, `eG = GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv n F` identifies the
rational points of `𝔾` with `GL_n(F)`.

## Results

**Matrices.**

- `IsColumnFiltered c A`: `A` agrees with the identity matrix on and below the diagonal and in
  the columns of index `< c`. `columnFiltration F n c` is the subgroup of `GL_n(F)` of such
  matrices; `columnFiltration_zero` identifies it for `c = 0` with
  `GeneralLinear.upperUnipotent n F`, `columnFiltration_n` shows it is trivial for `c = n`, and
  `columnFiltration_succ_le` shows it decreases.
- `columnEntries c A : Fin c → F` is the column `c` of `A` above the diagonal (zero when
  `n ≤ c`). On `c`-column filtered matrices it is additive (`columnEntries_mul`) and its kernel
  is the next filtration step (`columnEntries_eq_zero_iff`).
- `columnUnipotent c w`, the matrix `1 + N` where `N` has column `c` above the diagonal equal to
  `w` and all other entries zero, is an invertible element of `columnFiltration F n c` with
  `columnEntries c = w` (`columnUnipotent_mem`, `columnEntries_columnUnipotent`), depending
  continuously on `w` (`continuous_columnUnipotent`).
- `diagonalUnit n d` is the invertible diagonal matrix with entries `d 0, …, d (n - 1)`
  (`d : ℕ → Fˣ`). Conjugation by it preserves column filtration
  (`isColumnFiltered_diagonalUnit_conj_iff`) and multiplies the column `c` above the diagonal by
  the weights `d i / d c`, `i < c` (`columnEntries_diagonalUnit_conj`, with the scaling map
  `columnScaling d c` and `coe_det_columnScaling`).
- `diagonalEntry A k` is the `k`-th diagonal entry of `A`, extended by `1` for `k ≥ n`;
  `diagonalEntry_ne_zero` shows these entries are nonzero for an invertible upper triangular
  matrix, and `mul_inv_diagonalUnit_mem_upperUnipotent` shows that such a matrix divided on the
  right by its diagonal part is upper unitriangular.

**Rational points.** For `ν` with strictly decreasing coordinates:

- `mem_standardUnipotentPoints_iff`: `x ∈ U₀(F) ↔ eG x` is upper unitriangular.
- `mem_standardParabolicPoints_iff`: `x ∈ P₀(F) ↔ eG x` is upper triangular.
- `exists_compactOpen_standardUnipotentPoints`: every point of `U₀(F)` lies in a compact open
  subgroup of `U₀(F)`.
- `rationalColumnFiltration F n c` is the pullback of `columnFiltration F n c` by `eG`, and
  `diagonalUnit_mem_standardParabolicPoints` places the diagonal matrices in `P₀(F)`.
- `rationalMinimalModulus_diagonalUnit`: `δ₀` at `diagonalUnit n d` is
  `∏_{c < n} ∏_{i < c} |d i| / |d c|`.
- `rationalMinimalModulus_apply`: for every `p ∈ P₀(F)`,
  `δ₀(p) = ∏_{c < n} ∏_{i < c} |t_i| / |t_c|` with `t_k = diagonalEntry (eG p) k`.

## Proofs

**Identification of `P₀(F)` and `U₀(F)`.** The theorem `GroupScheme.generalLinearStandardParabolic`
(module `Langlands.GroupScheme.Rational.GeneralLinearStandardParabolicProof`) identifies the standard parabolic of a block shape with the block upper triangular group and its
radical with the block unipotent group. For the minimal parabolic the block shape is
`BlockShape.singletons n` (the private lemma `singletonRoots` shows its set of block simple roots
is empty); `BlockShape.singletons_mem_parabolic_iff` and
`BlockShape.singletons_unipotentSubgroup` turn the blocks into upper triangular and upper
unitriangular matrices. Compact open subgroups of `U₀(F)` are transported along `eG` from
`GeneralLinear.localFieldUpperUnipotentCompactOpenSubgroup` via
`QuotientIntegration.subgroupContinuousMulEquiv`.

**Diagonal points.** For `m = diagonalUnit n d`, the Library theorem
`HaarModulus.VectorFiltration.vectorFiltrationHaarModulus` (proof of
`VectorFiltrationHaarModulusStatement`, module
`Langlands.Analysis.Local.VectorFiltrationHaarModulusProof`) computes the Haar modulus of
conjugation by `m` on `U₀(F)` along a filtration with vector space quotients. The filtration
used is the column filtration `rationalColumnFiltration F n c`, `c = 0, …, n`: it starts at
`U₀(F)` and ends at the trivial group, `m` normalizes each step, and the map to the column `c`
above the diagonal is a continuous, open, surjective homomorphism onto `F^c` whose kernel is the
next step. Openness and surjectivity come from the continuous sections
`w ↦ x · columnUnipotent c (w - columnEntries c x)`. Conjugation by `m` acts on the `c`-th
quotient by the diagonal map with entries `d i / d c`, whose determinant has Haar modulus
`∏_{i < c} |d i| / |d c|` by `distribHaarChar_eq_residueNormalizedAbsoluteValue`.

**General points.** For `p ∈ P₀(F)` let `m` be the diagonal matrix of its diagonal entries.
Then `p m⁻¹ ∈ U₀(F)` lies in a compact open subgroup of `U₀(F)`, where `δ₀` is trivial by the
Library theorem `rationalMinimalModulus_eq_one_of_mem_compactOpen`; hence `δ₀(p) = δ₀(m)`, which is
the diagonal case.
