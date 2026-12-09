# Functions supported on a set of cell products in a cover of `GL_r`

The module `Langlands.Covering.KazhdanPatterson.KPLocalCellVectors` defines the functions on a
group `E` over `GL_r(R)` that are supported on a set `H N N'` lying over the cell
`T N(R) N⁻(R)` (diagonal torus, upper and lower unitriangular groups) and transform there by a
character of `H`. The set `H N N'` is the set of products in cell coordinates and need not be
open. These functions serve the construction in the proof of Lemma I.3.1 of Kazhdan and Patterson
(*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), printed p. 75) of sections supported near the
open Bruhat cell: with `N'` the conjugate of the lifted upper unitriangular group by a lift of the
longest Weyl element, the values on `N'` of the section factor at the selected torus coset, before
the additive character of the Jacquet integrand is applied, are the values of the function `φ`
below.
All declarations are in the namespace `Langlands.KazhdanPatterson`; `R` is a commutative ring.

## Matrices

- `upperTriangularSubgroup_inf_lowerUnipotent` (theorem): an invertible upper triangular matrix
  that is lower unitriangular is the identity.
- `diagonalMatrixUnits_mem_upperTriangularSubgroup` (theorem): diagonal matrices are upper
  triangular.
- `diagonalMatrixUnits_eq_one_of_mem_upperUnipotent` (theorem): a diagonal matrix that is upper
  unitriangular is the identity.

## Cell data and the cell vectors

Let `q : E →* GL_r(R)` be a group homomorphism and `H`, `N`, `N'` subgroups of `E`.

- `IsKPCellData q H N N'` (structure): `q` maps `H` into the diagonal matrices, `N` into the upper
  unitriangular group and `N'` into the lower unitriangular group; `q` is injective on `N` and on
  `N'` (its kernel meets them trivially); and `H` normalizes `N`.
- `IsKPCellData.eq_of_mul_eq_of_torus`, `IsKPCellData.eq_of_mul_eq` (theorems): the decomposition
  `g = h u l` with `h` over the diagonal torus (respectively `h ∈ H`), `u ∈ N`, `l ∈ N'` is unique.
  If `h u l = h' u' l'`, then `(h' u')⁻¹ h u = l' l⁻¹` lies over an upper triangular and a lower
  unitriangular matrix, hence over `1`; so `l = l'` by injectivity on `N'`, and then the image of
  `h'⁻¹ h = u' u⁻¹` is diagonal and upper unitriangular, which gives `u = u'` and `h = h'`.
- `kpCellSet H N N'`: the set of products `h u l`, `h ∈ H`, `u ∈ N`, `l ∈ N'`.
- `kpCellVector H N N' λ φ`, for a character `λ : H →* ℂˣ` and a function `φ : E → ℂ`: the function
  with value `λ(h) φ(l)` at `g = h u l` (for a chosen decomposition) and `0` off `kpCellSet`.
  Under `IsKPCellData` its value does not depend on the decomposition (`kpCellVector_apply`); it is
  `0` off `kpCellSet` (`kpCellVector_eq_zero`) and equals `φ(l)` at `l ∈ N'`
  (`kpCellVector_of_mem_lower`); a nonzero value forces a decomposition
  (`exists_of_kpCellVector_ne_zero`).

## Laws of the cell vectors

Under `IsKPCellData q H N N'`:

- `kpCellVector_mul_left` (theorem): `Φ(h₀ g) = λ(h₀) Φ(g)` for `h₀ ∈ H`.
- `kpCellVector_unipotent_mul` (theorem): `Φ(u₀ g) = Φ(g)` for `u₀ ∈ N`, since
  `u₀ h u l = h (h⁻¹ u₀ h) u l` and `H` normalizes `N`.
- `kpCellVector_mul_lower` (theorem): right translation by `l₀ ∈ N'` replaces `φ` by
  `l ↦ φ(l l₀)`.
- `mem_of_kpCellVector_mul_ne_zero` (theorem): if `Φ(τ l) ≠ 0` with `τ` over the diagonal torus
  and `l ∈ N'`, then `τ ∈ H`, by the uniqueness of the decomposition.

## Indicator functions of factorized subgroups

- `IsKPCellFactorization H N N' K'`: every `k ∈ K'` is a product `h u l` with `h ∈ H ∩ K'`,
  `u ∈ N` and `l ∈ N' ∩ K'`; that is, `K' ⊆ (H ∩ K') N (N' ∩ K')` (an inclusion, not an equality:
  the middle factor ranges over all of `N`).
- `kpCellVector_indicator_apply` (theorem): for `φ` the indicator function of such a `K'` and `λ`
  trivial on `H ∩ K'`, the value at `h u k` with `k ∈ K'` is `λ(h)`.
- `kpCellVector_indicator_mul_right` (theorem): under the same hypotheses the cell vector is right
  invariant under `K'`. Both sides vanish off `H N K'`, and on `H N K'` both are given by the
  previous theorem.
