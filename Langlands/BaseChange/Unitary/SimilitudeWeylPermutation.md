# Weyl elements of similitude groups as permutations of diagonal coordinates

Module: `Langlands.BaseChange.Unitary.SimilitudeWeylPermutation`.

Through a matrix model (`PrincipalSeries.BorelData.MatrixModel`, module
`PrincipalSeriesMatrixBruhat`), every element of the normalizer of the torus has monomial
matrix components. This module reads a Weyl element as the family of permutations of its
monomial components and records how the Weyl action moves diagonal coordinates.

## General linear groups

In the namespace `Langlands.GeneralLinear.BruhatNormalForm`:

- `monomial_ne_zero_iff`, `monomial_inv_ne_zero_iff`: the support of a monomial matrix
  `diag(d) · σ` is the graph of `σ`, and that of its inverse the graph of `σ⁻¹`;
- `monomial_conj_apply_perm`: conjugation by a monomial matrix moves the diagonal entries of a
  matrix along the permutation.

## Matrix models

For a matrix model `Y` of Borel data `B`:

- `Y.weylPerm x s` is the permutation of the monomial `s`-component of the chosen
  representative `Quotient.out x` of a Weyl element `x`, with `Y.toHom_out` giving the
  factorization `diag(d) · weylPerm x s`;
- `torusAction_eq_out`: the Weyl action on the torus is conjugation by the chosen
  representative;
- `toHom_torusAction_apply`: the Weyl action moves the diagonal entry at `i` to the position
  `weylPerm x s i`.

## Similitude groups

For a similitude model `C`:

- `toPi_ne_zero_iff_bar`: an entry `(i, j)` of the `x`-component of a similitude vanishes
  exactly when the entry `(rev j, rev i)` of the inverse of its `bar x`-component vanishes
  (the similitude equation in product coordinates, `twistPi_toPi`);
- `perm_bar_rev`: the permutations `σ` of a similitude with monomial components satisfy
  `σ (bar x) (rev j) = rev (σ x j)`;
- `mem_standardLevi_of_perm`, `coordinateBlock_perm_of_mem_standardLevi`: a similitude with
  monomial components lies in a standard Levi subgroup exactly when its permutations preserve
  the blocks;
- `fullTorusChart`, `leviTorusChart P`: the torus charts (`SimilitudeTorusLattice`) of the
  principal-series Borel data of `C` and of its standard Levi subgroups, together with
  `principalSeriesMatrixModel_toHom` and `standardLeviMatrixModel_toHom`;
- `TorusChart.latticeOrd_action`: the Weyl action on cocharacters permutes their lattice
  orders along `weylPerm`.

## Provenance

The identification of the relative Weyl group of a diagonal torus with permutations of the
coordinates, compatible with the involution `(w, i) ↦ (bar w, rev i)` of the unitary
structure, is the standard description of the Weyl group of a quasi-split unitary group
(Labesse, Duke Math. J. 61, 1990); the statements here are its matrix form for the
Library's similitude models.
