# Regular elementary levels for standard Levi subgroups of unitary similitude groups

This module applies the embedded-subgroup theorem
`SimilitudeModel.isElementaryTraceLevel` of
`Langlands.BaseChange.Unitary.SimilitudeRegularLevel` to a standard Levi subgroup
`C.standardLevi P` of a unitary similitude group. Such a subgroup consists of the
similitudes that are block diagonal, for the consecutive blocks `P.blocks w`, in every
coefficient factor \(B_w\).

## Block-diagonal factors in \(\mathrm{GL}_m\)

The first part works in \(\mathrm{GL}_m(E)\) over a field \(E\) with a block shape `B`.

- `blockIndicatorScalar B a b` is the family of diagonal entries equal to \(a\) on the
  block \(b\) and to \(1\) elsewhere. Write \(D_b\) for the diagonal matrix
  `Iwasawa.diagonalUnits (B.blockIndicatorScalar a b)`.
- `blockIndicatorScalar_conj_eq_of_mem_leviSubgroup`: conjugation by \(D_b\) fixes every
  block-diagonal matrix.
- `apply_eq_zero_of_blockIndicatorScalar_conj_eq`: suppose \(a \neq 1\) and \(y\) is
  fixed by conjugation with every \(D_b\). Then \(y\) vanishes off the diagonal blocks.
  Indeed, at a position \((x, z)\) with \(x\) in block \(b\) and \(z\) outside it,
  conjugation by \(D_b\) multiplies \(y_{xz}\) by \(a\).
- `diagonalUnits_conj_mem_lowerUnipotent` and
  `diagonalUnits_conj_mem_upperUnipotent`: conjugation by an invertible diagonal matrix
  preserves the lower and upper unitriangular groups.
- `factor_mem_leviSubgroup`: let \(g = l\,d\,u\) be block diagonal, with \(l\) lower
  unitriangular, \(d\) diagonal and \(u\) upper unitriangular, and fix some \(a \neq 1\).
  Then \(l\) and \(u\) are block diagonal. The proof conjugates the factorization by each
  \(D_b\). Since \(g\) is fixed, uniqueness of the lower–diagonal–upper factorization
  (`SimilitudeModel.singletons_factor_unique`) shows that \(l\) and \(u\) are fixed, and
  the previous lemma applies.

## Standard Levi subgroups

- `leviEntries P w i j` says that positions \(i\) and \(j\) of the factor \(w\) lie in the
  same block of `P.blocks w`. This relation is symmetric (`leviEntries_symm`).
- `isEntrySupported_standardLevi`: the entries of an element of the Levi vanish outside
  the blocks, so the inclusion is entry-supported by `leviEntries P`.
- `isFactorClosed_standardLevi`: the factors of an element of the Levi lie in the Levi.
  The proof applies `factor_mem_leviSubgroup` in each coefficient factor, with \(a\) a
  uniformizer (`Iwasawa.exists_isUniformizingElement`), which is not \(1\) because its
  valuation is below \(1\). The diagonal factor lies in the Levi by
  `torus_le_standardLevi`.
- `isClosedEmbedding_standardLevi_subtype`: the inclusion of the Levi is a closed
  embedding, by `isClosed_standardLevi`.

## Main result

`isElementaryTraceLevel_standardLevi` assumes:

- `K` is a compact open level of the Levi with underlying subgroup
  `C.K.subgroup.comap (C.standardLevi P).subtype`;
- `t` is an element of the Levi with `t.val ∈ C.T`;
- `C.IsRegularFor (C.leviEntries P) t.val` holds: in every coefficient factor, the
  valuations of the diagonal entries of \(t\) strictly increase inside every block.

It proves `Jacquet.IsElementaryTraceLevel K (C.regularCompactOpenLevel _)` for the
pulled-back upper unitriangular group, diagonal torus and lower unitriangular group,
the element `t` and the identity automorphism. Here the level is the regular level of
the Levi: its integral elements whose reduction is diagonal. The proof is the general
theorem `isElementaryTraceLevel` with the three conditions above.

## Provenance

The conjugation argument is a standard way to see that the Iwahori factorization of a
block-diagonal matrix is block diagonal. Propositions 7 and 8 of Labesse, *Fonctions
élémentaires et lemme fondamental pour le changement de base stable*, Duke Math. J. 61
(1990), hold for any unramified reductive group. The module
`Langlands.BaseChange.Unitary.SimilitudeSphericalSeparation` states them for the
similitude group and for each of its standard Levi subgroups
(`SimilitudeModel.ElementaryTraceWeights`, `SimilitudeModel.SphericalWeightSeparation`).
The Library's elementary trace formula takes the factorized-level hypothesis
`Jacquet.IsElementaryTraceLevel`, and this module supplies it for the Levi subgroups. `leviEntries` and
`blockIndicatorScalar` are internal definitions.
