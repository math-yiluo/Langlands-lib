# Rational transfer on the connected product

`OrderedChartStatement` is an internal comparison for the residual part
of the co-tempered intertwining relation of Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, §1.10. It combines the rational orbital comparison
`OrderedOrbitalStatement` and `Transfer.MatchingStatement` with local
solutions for one occurrence of transfer. The motivation for using a full
product test comes from `OrderedResidualStatement`. Its decomposition of
a match into a sum of matched tensors starts with a test on the product.

Fix ordered cuts `Y` at one packet key and one component group element.
`OrderedResidual.ProductChart Y m` uses the rational classes and quotient
integrands of `OrderedOrbits.Classes`. It requires the specified component
for the source terms above rational rows in the even orthogonal case.
Supported source tests have coordinates on the rational source. For each
test supported on the product of identity components, a single auxiliary
test must identify the target integrands after transport to the ordered
keys and read the chosen embedding's matching relation against all
supported sources. Conversely every auxiliary test must have a connected
product representative for its orbital integrands. Different auxiliary
tests can represent the same product test.

Over a nonarchimedean local field of characteristic zero, assume the two
comparison statements, this chart, `LocalMatching.LocalSolutions` for
its datum and the grid spanning condition `Y.GridSpan`. The conclusions
are `OrderedResidual.Geometry Y`, including smooth transfer on the
connected product, and `Y.Realizes`, the matching comparison on tensors.
With `Y.LeviCharts` over the same field, `Y.OuterRadicals`,
`Y.MeasuredDescent` and lifts satisfying the orbital and compact average
formulas at every cut, the same `Y` also has `Y.TestGeometry`. The
existence of these charts, local solutions, grid spans and lifts remains
an input.
