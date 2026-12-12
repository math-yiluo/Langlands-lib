# Elementary trace levels at regular points of matrix root data

This module concerns the Borel data `SimilitudeModel.principalSeriesBorel` (the diagonal
torus `C.T`, the upper unitriangular radical `C.N`, the hyperspecial level `C.K`) and
`SimilitudeModel.standardLeviPrincipalSeriesBorel P` (their intersections with a standard
Levi `C.standardLevi P`). For both it proves that every regular torus point of a matrix
root datum has an elementary trace level. This is the level hypothesis `hlevel` of
`PrincipalSeries.BorelData.elementaryTraceWeights_of`, which derives Labesse's elementary
trace weights (Proposition 7 of J.-P. Labesse, *Fonctions élémentaires et lemme
fondamental pour le changement de base stable*, Duke Math. J. 61 (1990), p. 524).

Throughout, `C : SimilitudeModel S (r + 1)` is a unitary similitude group of
\((r+1) \times (r+1)\) matrices. Its coefficient factors are the nonarchimedean local
fields \(B_w\), and `C.component w g` is the matrix of \(g\) in the factor \(B_w\).
`C.IsRegularFor E t` says \(v(t_{w,ii}) < v(t_{w,jj})\) for every entry \((w, i, j)\) in
\(E\) with \(i < j\), where \(v\) is the valuation of \(B_w\).

## Diagonal entries

- `SimilitudeModel.component_mul_apply_self`: for a diagonal similitude \(x\), the
  diagonal entries of \(x y\) are \(x_{ii} y_{ii}\).
- `SimilitudeModel.component_apply_self_ne_zero`: the diagonal entries of a diagonal
  similitude are nonzero.
- `SimilitudeModel.discreteValuation_lt_iff`: the normalized discrete valuation of
  \(B_w\) orders elements as the valuation of \(B_w\) does.
- `SimilitudeModel.IsRegularFor.mono`: regularity along a set of entries implies
  regularity along any subset.

## Block entries

`SimilitudeModel.blockEntries P w i j` (definition) says that the positions \(i\) and
\(j\) of the coefficient factor \(B_w\) lie in one block of the standard Levi shape `P`
(an `Option`); for `P = none`, standing for the full group, it holds for all positions.

- `SimilitudeModel.isPositiveEntry_iff`: the Library's positive entries
  `C.IsPositiveEntry P (w, i, j)` are the block entries with \(i < j\).
- `SimilitudeModel.blockEntries_none`: for `none` every position is a block entry.
- `SimilitudeModel.blockEntries_some`: for `some P` the block entries are
  `C.leviEntries P`.

## Regular points of matrix root data

`SimilitudeModel.isRegularFor_of_hasMatrixRootData`: let `R` be a root datum on torus
coordinates `T` of a Borel datum, matched to the diagonal matrix entries by
`C.HasMatrixRootData T R inclusion P`. Assume the inclusion of the torus sends its compact
part into `C.K`. If `t` is a regular torus point of `R` (all roots are positive at the
valuation of `t`), then `inclusion t` is regular along `C.blockEntries P`, that is,
along the positive entries.

Proof. Let \(\tau\) be the valuation of \(t\) and \(a\) the uniformizer section
`T.atUniformizer τ`. The root datum gives, for every positive entry, a root equal to the
entry weight or to twice it. The entry weight is the difference of the orders of the
diagonal entries of `inclusion a` at \(i\) and \(j\), so it is positive at \(\tau\).
The element \(t^{-1} a\) lies in the compact part of the torus. Its image in `C.K` has
diagonal entries of valuation one. Hence `inclusion t` and `inclusion a` have diagonal
entries of the same valuations.

## Elementary trace levels

Assume `S` is a Hausdorff topological ring.

- `SimilitudeModel.exists_elementaryTraceLevel`: for a matrix root datum of
  `C.principalSeriesBorel`, every regular torus point \(t\) has a compact open level \(J\)
  and a subgroup \(\bar N\) with
  `Jacquet.IsElementaryTraceLevel C.principalSeriesBorel.level J C.N C.T Nbar t 1`.
  The point is regular along all entries by `isRegularFor_of_hasMatrixRootData`, and
  `SimilitudeModel.isElementaryTraceLevel_self` gives the level.
- `SimilitudeModel.exists_elementaryTraceLevel_standardLevi P`: the same for a matrix
  root datum of `C.standardLeviPrincipalSeriesBorel P`, inside the Levi. The point is
  regular along the entries within the blocks of `P`, and
  `SimilitudeModel.isElementaryTraceLevel_standardLevi` gives the level.
