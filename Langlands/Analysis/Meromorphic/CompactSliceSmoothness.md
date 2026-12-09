# Smooth compact slices

Let \(f\) be a \(C^m\) function on a product of open sets in real normed spaces
and let \(K\) be a compact subset of the second open set. The map
\(x\mapsto (y\mapsto f(x,y))|_K\) is \(C^m\) into the continuous functions
on \(K\) with the supremum norm.

Currying yields continuity of the slices of the partial derivative. Applying
those derivative slices pointwise defines the derivative with values in
continuous functions on \(K\). For the derivative remainder, the mean value
bound on a ball in the first factor is uniform in \(y\in K\) because the
partial derivative slices are continuous in supremum norm. The induction
uses the universe lift of the codomain to accommodate spaces of continuous
linear maps, then maps the slices back by the inverse of that lift.
This gives `contDiffOn_compactSlice`, and all finite orders give
`contDiffOn_top_compactSlice`.

The construction uses Mathlib's compact-open topology on continuous maps,
its supremum norm for maps with compact domain, and the mean value
inequality for Fréchet derivatives on convex sets.
