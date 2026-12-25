# Comparison through rational coordinates

`orderedChart` proves `OrderedChartStatement`. At a single rational datum
the proof takes `LocalSolutions.existsMatches` and applies the existence
equivalence of `Transfer.MatchingStatement`. It uses the consistent
representatives (`NormData.consistent`) that define `LocalMatching.rows`.
This gives a raw match for every rational source test.

For a connected product test choose its auxiliary representative from the
embedding clause of `OrderedResidual.ProductChart`. The comparison of
orbital integrands in `OrderedOrbitalStatement` identifies rational
matching with matching on the ordered orbits. Composing the two
equivalences proves the required comparison for that product test.
Surjectivity of the row map (`Classes.covers`) carries the component
condition to every ordered row.

For smooth transfer first match the rational source, then use `cover` to
represent this match by a connected product test. The forward orbital
comparison gives ordered matching. The equivalence just proved gives
matching for the embedding, even if its auxiliary representative differs
from the one chosen by smooth transfer. Together with the given grid span
this proves `ProductChart.geometry`, that is `OrderedResidual.Geometry Y`.

`Geometry.realizesPair` derives `Y.Realizes` from this geometry by
specializing to the tensor of two connected tests. A nonzero tensor value
forces both coordinates into the identity components. Substitution in the
two group equalities identifies transport of the tensor with the tensor at
the ordered keys.

For the Levi part, each Levi chart supplies rational coordinates for the
supported source tests, connected representatives for the auxiliary tests
and local solutions. The same raw existence argument and the forward
orbital comparison then give `Y.LeviMatches`. The ordered test geometry
`Y.TestGeometry` is assembled from `Y.Realizes`, the given
`Y.OuterRadicals` and `Y.MeasuredDescent`, these Levi matches, the grid
span and the given lifts.
