# Diagonal reduction for the standard antidiagonal form

`AntidiagonalCartanStatement v r c` concerns a field `F` with valuation `v`, a
finite index set with an involutive permutation `r` having at most one fixed
index, and an involutive field endomorphism `c` preserving the valuation ring.
For a matrix `X`, its adjoint is `X♯ i j = c (X (r j) (r i))`. If
`X X♯ = μ I` for `μ ≠ 0`, there are two integral isometries `A` and `B` for
which `A X B` is diagonal. Here an integral isometry `U` has entries of valuation
at most `1` and satisfies `U U♯ = I`. The inverse `U♯` is integral by the
hypothesis on `c`. The theorem `antidiagonalCartan` proves this proposition.

## Proof

The matrix calculation uses `X♯ X = μ I` as well. This follows by scaling the
adjoint by `μ⁻¹` and reversing a one-sided matrix inverse. The entrywise
transpose preserves the similitude equation, by reversing the order in this
second equation. The valuation of `c(x)` equals that of `x`. Indeed, the
valuation-ring hypothesis and involutivity imply that comparing the values of
`c(x)` and `c(y)` is equivalent to comparing the values of `x` and `y`. Taking
`y = c(x)` gives equality.

The proof proceeds by induction on a reversal-stable set of indices `S`. Off the
block `S × S` all off-diagonal entries are already zero. The initial set contains
all indices, and a set of size at most one gives a diagonal matrix.

1. Choose an entry of maximal valuation `γ` in the block. The similitude
   equation and `μ ≠ 0` give `γ > 0`. A maximal entry can be chosen in a row
   and column indexed by nonfixed indices. Otherwise all entries at the
   intersection of such rows and columns have valuation strictly less than `γ`.
   These rows and columns are isotropic. A coordinate at a fixed index with
   valuation `γ` would give a unique dominant summand in its own pairing, so its
   value is also strictly smaller. The only possible maximal entry would then
   be at the intersection of the fixed row and column. Its pairing with itself
   gives `v(μ) = γ²` by the same dominant-summand argument. The pairing of a
   nonfixed row with its partner gives `v(μ) < γ²`, a contradiction.
2. A column permutation commuting with `r` moves the pivot to `(f,f)` for a
   nonfixed `f`. Divide column `f` by the pivot to obtain an integral isotropic
   vector `w` with `w_f = 1`. Form a matrix `U` with column `f` equal to `w`,
   column `r f` equal to the coordinate vector `e_(r f)`, and every other column
   `j` equal to `e_j - c(w_(r j)) e_(r f)`. Their pairings give `U♯ U = I`, so
   multiplying by `U♯` clears column `f` off the diagonal. The identity column
   `r f` of `U` makes row `f` of `U♯` an identity row. Thus the original
   maximal-valuation bound still holds in the pivot row. Applying the same
   construction to the transpose clears row `f` while preserving the cleared
   column.
3. The similitude equations force the off-diagonal entries of row and column
   `r f` to vanish as well. For example, in the product with the adjoint, the
   entry `(i,r f)` is now the entry `(i,r f)` of the reduced matrix multiplied
   by the conjugate of the nonzero pivot. The product is scalar, which gives
   the vanishing for `i ≠ r f`. Transposition gives the row version. The
   induction now uses `S` with the pair `{f,r f}` removed. All operations
   preserve the block structure for `S`, and the left and right factors are
   products of integral isometries.

This is a coordinate proof of the diagonal reduction used in the Cartan
argument for the standard antidiagonal unitary form. Tits, *Reductive groups
over local fields*, §3.3.3, gives the general Cartan decomposition with a
special maximal compact subgroup. The calculation here uses the valuation and
the given form and applies in any characteristic.

The Iwasawa decomposition also uses `OffDiagonalOn.mul`, the coordinate `pairing` and its column identity, the isotropic completion `exists_isometry_col`, and the permutation isometries `exists_paired_perm` and `perm_isometry`.
