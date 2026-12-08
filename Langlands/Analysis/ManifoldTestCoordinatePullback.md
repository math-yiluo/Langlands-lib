# Pullback of manifold tests supported in a smooth chart

`ManifoldTestFunction.localCoordinatesPullback` pulls a manifold test
back through a smooth chart parametrization and extends by zero
outside the chart domain. It assumes that the topological support of
the test lies inside the chart image, and that this image lies inside
the extended manifold chart used to define the coordinate test
domain.

The topological support of the pullback is contained in the inverse
chart image of the original compact support. This compact set lies
inside the chart domain. Smoothness follows from composition inside
that domain and local vanishing outside it. With a smooth inverse
chart, extending the pulled-back test to the manifold recovers the
original test by the inverse chart identities and the support bound.
