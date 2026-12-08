# Column Fourier coefficients of functions on a cover of `GL_{r+1}(𝔸_K)`

This module carries the column-by-column analysis of `Langlands.Automorphic.CuspidalWhittaker`
(the modules `Columns` and `WhittakerCoefficient` there) from functions on `GL_{r+1}(𝔸_K)` to
functions on a topological group `E` with a homomorphism `p : E →* GL_{r+1}(𝔸_K)`. It is the
input of `Langlands.Covering.GenuineCuspidalWhittaker.Vanishing`, which proves that a cuspidal
function on such a cover whose Whittaker coefficient vanishes is zero. That is the classical
argument of Piatetski-Shapiro and Shalika for the nonvanishing of the Whittaker coefficients of
cusp forms on `GL_{r+1}`. Kazhdan and Patterson use it for the metaplectic covers in the proof of
Theorem II.2.5 of *Metaplectic forms* (Publ. Math. IHÉS 59, 1984). The Lean statements and proofs
are this module's own and follow the linear module step by step. Identities between upper
unitriangular matrices are moved to `E` along a homomorphic lift of `N(𝔸_K)`. All results are
proved; the only standing hypothesis is `CompactSpace (AdeleQuotient K)`.

Matrices are indexed by `Fin (r + 1)` (0-indexed). `N` is the upper unitriangular group,
`u_{col}(y) = colUnit col y` is the element of `N` whose column `col` above the diagonal is `y`,
and `blkUnit m c X` is the element whose block `i < m ≤ j ≤ c` is `X`.

## Matrix facts

The section `Membership` holds facts about matrices over a commutative ring. `colUnitHom col` is
`y ↦ u_{col}(y)` as a homomorphism `Multiplicative (Fin n → R) →* N`. `truncCols c X` keeps the
coordinates in the columns `≤ c`, and `blkUnit_truncCols` says that `blkUnit m c` only sees them.
`colUnit_eq_blkUnit` writes a column element as a block element of width one.

## The compatible lift

`CompatibleBorelLift U` is a homomorphism `l : N(𝔸_K) →* E` with four properties:

- `proj`: `p ∘ l` is the inclusion;
- `block`: `l` agrees with the lifts `U.lift` of the block radicals (the Library's
  `IsCompatibleBorelLift`);
- `rational`: `l` agrees with `s` on `N(K)`;
- `conj_colUnit`: if a rational `g` is the identity in the rows and columns `≥ col`, then
  `l(u_{col}(y)) s(g) = s(g) l(u_{col}(g⁻¹ y))`.

`conj_colUnit_of_proj` proves the last property for every homomorphic lift through a `p` whose
kernel is central and killed by some `n > 0`. The two sides of the equation are not
homomorphisms in `y` (both send `0` to `s(g)`); the proof compares the homomorphisms
`y ↦ s(g)⁻¹ l(u_{col}(y)) s(g)` and `y ↦ l(u_{col}(g⁻¹ y))`, which have the same image under `p`.
Their domain `Multiplicative (Fin (r + 1) → 𝔸_K)` consists of
`n`-th powers (`pow_surjective_multiplicative`), so they agree (`hom_eq_of_pow_surjective`), and multiplying by `s(g)` on the left gives the
displayed equation. `CompatibleBorelLift.ofSplitting` builds a compatible lift from the
Library's canonical splitting `borelUnipotentSplitting`, for `p` surjective with such a kernel.

`colLift col y = l(u_{col}(y))` and `blkLift m c X = l(blkUnit m c X)`. They are continuous
(`continuous_colLift`, `continuous_blkLift`). `blkLift_eq_lift` identifies `blkLift m c X` with
`U.lift` of the block part of `truncCols c X`, which gives continuity. The product rules of the
linear module hold for the lifts because `l` is a homomorphism: `colLift_mul`, `blkLift_mul`,
`colLift_truncVec_mul_blkLift`, `colLift_mul_blkLift_split`, `blkLift_updateCol_mul_colLift`,
`blkLift_eq_colLift`. The rational points lift to `s` (`colLift_ratVec`, `blkLift_ratVec`), and
`colLift_mul_of_isBlk` is the conjugation property in these coordinates.

## Level properties

Fix a subgroup `H` of `E` and `a₀ ∈ K`. Let `ψ = adelicCharacter K` be the Library's standard
character of `𝔸_K / K`. For `F : E → ℂ` and a level `c`:

- `RationalMirInvariant s c F`: `F(s(γ) e) = F(e)` for every `e` and every rational `γ` with
  `IsMir c γ`, that is, `γ` is the identity in the rows `≥ c` and the columns `> c`.
- `L.BlockVanishing H c F`: for `1 ≤ m ≤ c` and `e ∈ H`, the integral of
  `X ↦ F(blkLift m c X · e)` over `(𝔸_K / K)^{(r+1)×(r+1)}` vanishes.
- `L.Equivariant a₀ c F`: `F(l(u) e) = ψ(a₀ · superSum c u) F(e)` for all `e` and every
  `u ∈ N(𝔸_K)` with `IsUpperColId c u` (columns `≤ c` those of the identity). Here
  `superSum c u = Σ_{i ≥ c} u_{i,i+1}` (Library).

The invariance is required at all points, the block vanishing only at the points of `H`, and the
transformation law at all points.

## The column coefficient

For `c < r`, `L.colCoeff a₀ c F e` is the Fourier coefficient of `y ↦ F(colLift (c+1) y · e)` at
the character `y ↦ ψ(a₀ y_c)`:

```text
colCoeff c F (e) = ∫_{(𝔸_K/K)^{r+1}} F(l(u_{c+1}(y)) e) conj(ψ(a₀ y_c)) dy.
```

For `c ≥ r` it is `F e`, a value the module never uses. `RationalMirInvariant s (c + 1) F` makes
the integrand periodic (`isPeriodic_col`), and `continuous_colCoeff` gives continuity.

## The four steps

Assume `c < r`, `F` continuous, and `RationalMirInvariant s (c + 1) F`.

1. **Invariance** (`mirInvariant_colCoeff`): `colCoeff c F` satisfies
   `RationalMirInvariant s c`. A rational `γ` with `IsMir c γ` is the identity in the rows and
   columns `≥ c + 1`, so `colLift_mul_of_isBlk` moves `s(γ)` past the column element at the cost
   of `y ↦ γ⁻¹ y`. Row `c` of `γ` is a unit vector, so the character is unchanged
   (`fourierCoeff_ratMulVec`).
2. **Equivariance** (`equivariant_colCoeff`): `L.Equivariant a₀ (c + 1) F` gives
   `L.Equivariant a₀ c (colCoeff c F)`. The argument is that of the linear module, with the
   factorization `u = u_{c+1}(y₀) u'` and the conjugation of `u'` past the column taken in `E`
   through `l`.
3. **Cuspidality** (`blockVanishing_colCoeff`): if `l(N(𝔸_K)) ⊆ H` and
   `L.BlockVanishing H (c + 1) F`, then `L.BlockVanishing H c (colCoeff c F)`. The integral of a
   block translate of the column coefficient is rewritten by the splitting identities as an
   integral over the enlarged block `blkLift m (c + 1)`, of the entries `(i, j)` with
   `i < m ≤ j ≤ c + 1` (so of the `c + 2 - m` columns `m, …, c + 1`), with column `c + 1`
   replaced. Fubini's theorem
   (`torusIntegral_comm`) then reduces it to block vanishing at level `c + 1`, at the points
   `colLift (c+1) y · e` of `H`.
4. **Nonvanishing** (`eq_zero_of_colCoeff_eq_zero`): suppose `H` contains `s(γ)` for every
   rational `γ` with `IsMir r γ`, `a₀ ≠ 0`, and `L.BlockVanishing H (c + 1) F`. If `colCoeff c F`
   vanishes on `H`, then so does `F`. By Fourier uniqueness (`eq_zero_of_fourierCoeff_eq_zero`) it
   suffices that every Fourier coefficient of `y ↦ F(colLift (c+1) y · g)`, `g ∈ H`, vanishes.
   - A character with a nonzero entry in a row `≥ c + 1` gives zero, because the function does
     not depend on those coordinates.
   - The trivial character gives the block integral of width one at level `c + 1`, which is
     zero.
   - A character supported in the rows `≤ c` with nonzero entry `a_c` is moved to `a₀ e_c` by a
     lifted rational lower triangular matrix that is the identity outside row `c`
     (`fourierCoeff_col_transform`), and that coefficient is `colCoeff c F` at a point of `H`.
   - A character supported in the rows `< c` is first moved by a rational transvection to one
     with nonzero entry in row `c`.

   The groups `H` with these properties include `E` itself.
