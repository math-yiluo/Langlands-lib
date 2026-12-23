# The empty cut in the twisted geometric comparison

For a positive general linear rank an empty cut set corresponds to a single
block. This gives the full parabolic among the terms of AGIKMS §4.3,
pp. 84–86. Its normalized induction after Jacquet is identified with the
original representation by `GLComplex.wholeEquiv`. The map evaluates the
section at one and removes the coinvariant quotient by the trivial radical.

`whole_intertwines` checks the unsigned twisted operator on this term.
The group automorphism fixes the identity. On the coefficient there the
operator takes the Jacquet class of a vector to the class of its transform,
by `stableValue_mk`. Surjectivity of the Jacquet projection therefore gives
the intertwining identity on all sections.

`emptyFlag` applies the single-cell construction to this equivalence, for any
source shape and any coordinate permutation. For a column realization,
`Columns.weylData_of_proper` uses this flag at the empty cut and the support
filtration evaluation criterion at all nonempty stable cuts. Only the latter
are included in `Columns.ProperEvaluations`.
