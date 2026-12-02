# Matrix charts at split places of a number-field central simple algebra

Let `A` be a central simple algebra over a number field `F` and suppose
`Module.finrank F A = n ^ 2`. The definition `cofiniteFiniteSplittingCharts`
returns the finite set of nonsplit finite places and a chart from the completed
algebra to `Matrix (Fin n) (Fin n)` over the local field at each place outside
that set. The definition `complexPlaceSplittingChart` gives a chart of the same
size at every infinite place when `F` is totally complex.

The finite-place construction uses `Langlands.Brauer.finite_nonsplitFinitePlaces`
to form the exceptional set. At any remaining finite place, splitting gives a
matrix chart of some positive size. The infinite-place construction identifies
the completion with `ℂ` and applies `Langlands.Brauer.isSplit_of_isAlgClosed`.
In both constructions, `Langlands.CentralSimple.matrix_size_eq_reducedDegree`
identifies the size of the chart with the square root of the given dimension,
which is `n`.

These constructions supply the matrix identifications at split places in the
setting of Badulescu, *Global Jacquet–Langlands correspondence, multiplicity
one and classification of automorphic representations* (2008), §4, printed
pp. 408–409.
