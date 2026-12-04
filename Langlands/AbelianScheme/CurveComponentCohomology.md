# Component counts and cohomology of proper curves

The finitely many connected components of a Noetherian scheme are open and
closed. Étale cohomology of a clopen decomposition is the product of the
cohomology groups of the pieces. In degree zero a connected scheme has one
copy of the cyclic coefficient group. Thus
`card_sheafH_zero_constantZMod_of_isNoetherian` computes the order in terms
of the component count.

For a reduced proper scheme over an algebraically closed field, each
connected component has global function ring equal to the base field.
`finrankH_zero_unit_of_isProper_reduced` sums those dimensions through the
clopen decomposition.

For a smooth proper scheme of dimension at most one over an algebraically
closed field, the degree-one cyclic cohomology of each one-dimensional
component has order $n^{2g}$ when $n$ is invertible. This follows from the
smooth curve Kummer calculation and a choice of primitive root of unity.
On the zero-dimensional components, first étale and structure-sheaf
cohomology both vanish. Taking the product of the étale orders and adding
the arithmetic genera proves
`card_sheafH_one_constantZMod_of_smooth_isProper`.
[Stacks Project, Tag 03PK](https://stacks.math.columbia.edu/tag/03PK)
