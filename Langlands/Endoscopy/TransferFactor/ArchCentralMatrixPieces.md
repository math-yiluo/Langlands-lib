# Comparing two product decompositions by local matrices

The special and stable orbital measures can have different finite
decompositions. This construction combines `Piece.Covers` from
`ArchCentralOrbitalPieces` with the local comparisons in
`ArchCentralFibreMatrix`. It uses the tail integrals after summation
over the pieces, so there is no need to pair the pieces individually.

## Finite coefficient calculation

Let \(i\) run through a finite set of places. At each \(i\) fix a
finite set \(A_i\) of columns. Given scalars \(s_j\) and matrices
\(R_i\) with rows \(j\) and columns in \(A_i\), `Piece.coefficients`
is the array
\[
  d_{s,R}(p)=\sum_j s_j \prod_i R_i(j,p_i), \qquad p\in\prod_i A_i .
\]
`Piece.expand_matrix` distributes the product of the finite sums
and interchanges summations to prove
\[
  \sum_j s_j\prod_i(R_i x_i)_j =
       \sum_p d_{s,R}(p)\prod_i x_i(p_i).
\]
Thus equality of two arrays is sufficient for equality of these
expressions on all tuples of complex vectors. `Piece.coefficients_iff`
also proves necessity for **all** such vectors by choosing standard
basis vectors. The values of orbital integrals need not range over
all vectors.

## Orbital integrals

For two families of pieces, `PieceComparison` chooses at each place
a finite list of source fibres, with vector of evaluations \(x_i(f_i)\).
Its `source` field expresses the local integral of special piece \(j\)
as \((R_i x_i(f_i))_j\). The `target` field requires `Local.FibreMatrix`
for these fibres and the stable pieces with matrix \(T_i\). Thus for
each stable piece \(k\) the source expression \((T_i x_i(f_i))_k\)
can be interpolated together with its target integral using the
regular rows. The `balance` field is \(d_{s,R}=d_{t,T}\) for the two
lists of tail integrals. `PieceComparison.reexpand` applies the
finite calculation to express the special sum using \(t,T\).

`Coordinates.MatrixPieces` asks for such a comparison and both
measure covers for every linked pair and every stable orbital datum.
This includes singular conorms. `matrixPieces_of_orbitalPieces` uses
identity matrices to recover the case of paired pieces.

* `localExpansion_of_matrixPieces` uses the special and Kappa
  orbital statements, connected reductivity, quasi-semisimplicity
  and split regularity, and requires all the global products to be
  tests. Reexpanding the special sum gives a `LocalExpansion` indexed
  by the stable pieces. This yields `PureMatching` by
  `pureMatching_of_localExpansion`.
* `weighted_of_matrixPieces` uses the orbital averaging inputs with
  the same group hypotheses and requires test membership only for
  the original two products. The comparison of local regular rows
  for each central translate passes to the rows of \(T_i\) by
  `FibreMatrix.scale_eq`. The product of the local multipliers
  therefore factors out of the reexpanded sum.
* `averaged_of_matrixPieces` applies `OrbitalAverage.averaged` for
  the specified elliptic measures when this multiplier is trivial.

These implications require the covers and the coefficient comparison
as input. They do not establish the measure decompositions, the local
asymptotics, or the cancellation of the multiplier for a given datum.
