# Smooth test functions and distribution continuity on real manifolds

`manifoldTestFunctions I M` is the complex submodule of functions on `M` that
are smooth for the real manifold structure and have compact topological
support. `ManifoldTestFunction I M` is its underlying type.

`ManifoldTestFunction.IsDistribution D` is a localized continuity criterion for
a complex-linear functional `D` on these tests. For the extended chart `e` at
each point and each compact set `L` inside its target, it bounds `‖D f‖` on tests supported in
`e.symm '' L` by a constant times the sum of the uniform norms on `L` of the
coordinate derivatives through some order `N`. The zeroth term is the uniform
norm of the function itself. Both `N` and the constant may depend on the chart
and `L`. The definition uses `iteratedFDerivWithin` with the chart target as the
domain. On a smooth boundaryless manifold this target is open, so these are the
ordinary derivatives of `f ∘ e.symm` there.

This is the chart form of continuity for the usual smooth test-function
topology on a finite-dimensional, Hausdorff, second-countable manifold.
On a fixed compact support inside a chart, the coordinate derivative seminorms
give the fixed-support topology, and continuity of a linear functional gives
an estimate involving finitely many of them. For a general fixed compact
support, a finite smooth partition of unity on a neighborhood of the support
decomposes each test into pieces supported on fixed compact subsets of charts.
The Leibniz rule bounds the seminorms of the pieces by seminorms of the original
test. The chart estimates therefore give continuity on each fixed support and
hence on the locally convex inductive limit.

The criterion provides the test space and continuity used for distributions
on the whole group in Bouaziz's notation `𝒟(G)`. The chart estimates spell out
the test-function continuity in the manifold model.
[Bouaziz (1994), §3.1, p. 579 and Corollary 3.3.2, p. 582](https://www.numdam.org/item/10.24033/asens.1701.pdf)
