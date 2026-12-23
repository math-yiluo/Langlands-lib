# Homogeneous toral generators with linear group action

Let $T$ be homogeneous polynomial generators of the Weyl invariants of a root
datum $P$ over a field $k$, and let $\delta$ act on $P$ through a group
$\Gamma$. The `InvariantCoordinates.action` on the polynomial algebra takes
an invariant expressed in $T$ to its transport by $\delta_g$, again expressed
in $T$. The condition `LinearAction` says that each generator transforms by
an ordinary homogeneous polynomial of degree one in the generators.

The theorem `exists_linear` constructs generators of the same degrees with
`LinearAction` when $\Gamma$ is finite of order invertible in $k$. In the
case of a Levi quotient chart, `exists_linear_of_regular` obtains such a
system from an ambient regular vector over an extension field in which both
the ambient Weyl order and the acting group order are invertible. This uses
`LeviQuotientChart.generators_of_regular` and descends invertibility of the
acting group order to the field of coefficients.

The proof of `weighted_iff` passes from a polynomial in the basic invariants
to the corresponding polynomial in toral coordinates. Its component of
ordinary degree $n$ is the image of the component of weight $n$ by
`Ngo.weighted_component_substitution`. The substitution is injective, so
homogeneity is equivalent on the two sides. Root datum automorphisms induce
linear substitutions on toral coordinates. They therefore preserve ordinary
homogeneity there and weighted homogeneity in the generators. Applying
`GradedSubstitution.PreservesWeights.linearize` and composing the resulting
coordinate change with $T$ gives the desired generators. The same equivalence
of homogeneity verifies their degrees for every character basis.
