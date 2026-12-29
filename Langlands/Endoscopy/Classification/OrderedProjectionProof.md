# Reading the projected image on packet rows

`PacketTable.Transfers.orderedProjection` proves
[`OrderedProjectionStatement`](OrderedProjection.md). The transfer map
supplies values on the strongly regular rows at one elliptic coordinate.
These give the diagonal of the packet grid. The proof recovers the full
grid from those values using `DenseRows`.

## Separation and generation

For a connected product test \(k\), the value of its grid at a pair of
rows is a continuous linear function of the evaluations of all pure
tests at those rows. More precisely, writing
\(v_{ij}(t)=\operatorname{grid}(\operatorname{pair}(t))(i,j)\),
`DenseRows.separates` constructs a single continuous linear functional
\(L\) with \(L(v_{ij})=\operatorname{grid}(k)(i,j)\) for every \(i,j\).
The proof proceeds by induction on the span of pure products.
A pure test uses one coordinate projection.
Addition, scalar multiplication and zero preserve continuity and the
evaluation formula. If the diagonal of \(k\) vanishes, this linear
function vanishes on all scalar multiples of diagonal evaluations.
Its kernel is closed, so `DenseRows` gives vanishing at every pair.

`grid_span_of_values` works with a submodule \(U\) of test classes and
a linear map from classes to functions on rows. Let \(P\) consist of
connected products whose grids belong to the required span of
rectangular and exchange grids. For a pure test whose class lies in \(U\),
take a supported source test matching its diagonal. The pure test's grid
\(M\) satisfies
\[
  M_{ij} M_{\delta\delta}=M_{\delta j} M_{i\delta}.
\]
Scaling the source test by \(M_{ij}\) therefore supplies a witness for
the rectangle at \(i,j\). This puts the pure product in \(P\).
Generation now puts the values of all of \(U\) in the diagonal image
of \(P\). For any matched connected product, choose an element of \(P\)
with the same diagonal and apply separation to the difference.

## Reading a stable class

`read_values` chooses a section \(J\) of the chart's surjection from
rational strongly regular rows to packet rows. At \(i\) it evaluates a
stable class at \(J(i)\) and multiplies by the chart scale divided by
the square root of the auxiliary discriminant there.
[`Auxiliary.discriminant_ne_zero`](../SimultaneousTransfer/AdjointPower.md)
justifies this division. In [`Transfer.MatchingStatement`](../Transfer/Matching.md)
the normalized stable orbital integral and the normalized transfer sum
both carry this same square root. After cancellation, the two raw
integrals have exactly the scale in
[`OrderedOrbitalStatement`](OrderedOrbital.md). Thus the resulting
linear map \(E\) reads the diagonal on pure target classes. If a stable
class has the transfer values of a rational source test, \(E\) reads
the source orbital sums of its packet representative on the same rows.

## Applying the simultaneous image equality

In `gridSpan_of_projection`, take \(U\) to be the chosen projection of
the simultaneous image. The image equality in `NonarchimedeanStatement`
identifies this with the projection of the range of the transfer map.
Lift a source quotient class to a rational test and use the assumed
coverage to find a supported packet test. This realizes \(E(q)\) for
each \(q\in U\). Conversely the chart sends a
supported test to a rational source test, so its matching values come
from a class in \(U\). This proves both image conditions used above.
`orderedProjection` finishes by supplying diagonal separation from
`DenseRows`. The argument assumes coverage, density, generation by the
pure classes in \(U\), the simultaneous image statement and the two
orbital comparison statements.
