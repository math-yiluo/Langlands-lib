# The Harris–Clozel statements as cases of the simple global correspondence: proof

The module `Langlands.Shimura.Unitary.HarrisClozelSupercuspidalCorollariesProof` proves
`harrisClozelSupercuspidalCorollaries : HarrisClozelSupercuspidalCorollariesStatement`.

## Proof

Assume `DivisionAlgebraSupercuspidalGlobalTransferStatement` and
`DivisionAlgebraSupercuspidalMultiplicityOneStatement`.

- For the Harris statement, the datum `D` gives the finite dimension, the centrality, the
  dimension `(r + 1)²` and (with `D.IsDivision`) the invertibility of nonzero elements of `A`;
  together with `v ≠ w`, the division and split hypotheses and the matrix chart over the infinite
  adele ring (`InfiniteAdeleMatrixChart.nonempty_infiniteAdeleRing_tensor_equiv_matrix`, from the
  dimension) it is a two-place datum `IsTwoPlaceDivisionDatum A r v w`. The source class
  `IsSupercuspidalTransferSource` is given by the triviality on the split centre, the
  irreducibility and admissibility of the components, the supercuspidality at `v` and the square
  integrability at `w`. The transfer statement then gives the conclusion of the Harris
  statement.
- For `HarrisClozelSupercuspidalMultiplicityOneStatement`, the same datum is a two-place datum,
  and the constituent of `T` at `v` that is a division local transfer of the supercuspidal
  component of `P` at `v` puts `T` in the class `IsSupercuspidalDivisionSummand A r v`
  (`LocalRealization.isSupercuspidal_iff_representation` turns the supercuspidality of the
  presented component into that of its representation). Multiplicity one then gives `T = T'`.
