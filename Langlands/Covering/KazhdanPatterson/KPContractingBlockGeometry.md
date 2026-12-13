# Power fibres and Weyl factors under block scalar translation

`Langlands.KazhdanPatterson.kpContractingBlockGeometry` proves
`KPContractingBlockGeometryStatement` for a characteristic-zero nonarchimedean
local field and positive exponent \(n\).

## Roots of a regular matrix

In `regular_power_fibre`, fix a diagonalization of \(g\) over the splitting
field of its characteristic polynomial. Its diagonal entries \(a_i\) are
distinct by separability. In these coordinates any \(t\) with \(t^n=g\)
commutes with the diagonal matrix, so
`BaseChange.WeylTorus.eq_diagonal_of_commute_diagonal` makes \(t\) diagonal
as well. Its entries \(d_i\) satisfy \(d_i^n=a_i\). The map to these entries
embeds the fibre into the finite product of the `nthRootsFinset` of the
\(a_i\), since conjugation and field extension are injective. The \(d_i\)
are distinct because their powers are distinct. Factoring the characteristic
polynomial of a diagonal matrix into linear factors and descending separability
gives regular semisimplicity over the base field.

## Translated blocks

Split the characteristic polynomial of the original block embedding. Every
block characteristic polynomial divides it, so each regular block \(x_i\)
diagonalizes over this same finite extension, with distinct entries
\(d_{ik}\). As in `BaseChange.compactJacquetChamberRegularity`, concatenate
the block diagonals using `BlockShape.indexEquiv`. The argument here uses
only strict separation between different blocks.

The diagonalizers are unchanged by scalar multiplication. In the spectral
norm on the extension, the entries of \(a_i^j x_i\) have norms
\(\|a_i\|^j\|d_{ik}\|\). Strict increase of the normalized absolute values
implies strict increase of the base norms by valuation comparison. For
\(i<i'\), the powers of \(\|a_i\|/\|a_{i'}\|\) tend to zero. Since all entries
are nonzero and there are finitely many pairs, the valuations are eventually
strictly ordered across all blocks simultaneously. Within each block,
multiplication by a unit preserves distinctness. Thus the ambient matrix is
regular semisimple. Every root commutes with its power and hence belongs to
the Levi by `BaseChange.glCentralizer_le_leviSubgroup_of_isRegularSemisimple`.

For the translated tuple \(y\), apply
`BaseChange.weylDiscriminant_eq_block_prod_inv_modulus` to these same
strict cross-block inequalities. The absolute ambient discriminant is
\(\prod_i |D(y_i)|\) times the inverse upper parabolic modulus. Multiplying
by the modulus and applying `NNReal.sqrtHom` yields the half-modulus identity
after coercion to the complex numbers. Finally,
`BaseChange.weylDiscriminant_scalar_mul` replaces each \(D(y_i)\) by
\(D(x_i)\).
