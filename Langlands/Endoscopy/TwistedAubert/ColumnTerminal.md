# The normalized source and the terminal sign

For a standard induction of ordered cuspidal columns as in AGIKMS
§§4.1–4.3, `GLComplex.Columns.NormalizedSource` records an irreducible
input of the given cuspidal support, a common twist and the preservation
of nonzero Whittaker functionals for a common character. The field has
its canonical topology.

`NormalizedSource.embedding` obtains a twisted embedding from the
generic socle calculation. `NormalizedSource.terminal` forms the
complex on its cokernel and applies the geometric comparison to the
resulting exact sequence. The calculation uses the pinned involution,
the Borel Haar measure, Weyl data for the actual column induction and
a surjection intertwining the middle operator with the operator on an
irreducible quotient. For $m$ pairs of columns it gives the sign
$(-1)^m$ on the terminal object.

`GLComparison.normalized_of_source` uses the same embedding with the
Haar measure transported from the target of the packet table. A labeling
identifies the number of pairs with the count in the infinitesimal
parameter. This gives the general linear normalization used in AGIKMS
§5.4.

`RowContext.terminal_of_columns` specializes the terminal comparison to
the two chosen Arthur rows. The source supplies the pinned twist and
positive degree, and the target supplies irreducibility. The result
assumes the normalized source, the intertwining surjection, the Weyl
data and agreement of the resulting sign with `MixedCross.sign`.
