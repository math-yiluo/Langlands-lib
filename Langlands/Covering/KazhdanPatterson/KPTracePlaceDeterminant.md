# Independent determinant twists in normalized trace comparisons

`KPTracePlace.UntwistComparisonStatement` concerns a finite family of trace
places and an arbitrary index type for tuples of genuine covering terms.
Suppose the summable product comparison of `KPTracePlace.Comparison` holds
with the ordinary traces taken in `TwistedModel`s. Each such model is an
admissible representation equivalent to a twist of the original representation
by $\chi\circ\det$, where $\chi$ is smooth and unitary and trivial on the
$n$th roots of unity. The characters and models can be chosen independently
at each place. Then a comparison holds with the original linear terms and
a family of covering terms on the same index type. The normalization factors
are unchanged.

## Proof

This extends the local determinant twist argument of `KPLiftDeterminantTwist`
to test functions and summable products. Take a smooth $\eta$ with
$\eta(a^n)=\chi(a)$ by `exists_smooth_root_of_trivial_on_roots`. The norm
of $\eta$ is one because $\chi$ is unitary. Weight the linear and covering
tests by $d=\chi^{-1}\circ\det$ and $e=\eta^{-1}\circ\det\circ p$ respectively,
where $p$ projects to the linear group.

In `weight_matches` the two central averages of the weighted functions are
computed using the original functions and central characters multiplied by
the restrictions of $d$ and $e$. These characters are compatible because
$e$ is trivial on the coefficient group and its value on the lift of $a^n$
equals $d$ on the scalar $a$. The remaining factors $d$ and $e$ are constant
on conjugacy classes and agree at each element and its star image, preserving
the orbital integral identity for every pair of compatible characters.

On the linear side equivalence invariance of the trace and
`Character.distribution_twist_weightedTest` cancel the twisting character.
On the covering side `weight_term` twists each representation by $e$, keeping
it genuine, irreducible and admissible, with unitary central character. This
changes the original covering trace to the trace on the weighted function.
`untwistModel` makes these choices independently of the input pair. Applying
the assumed `HasSum` identity to the weighted tests proves `untwistComparison`
by termwise equality.
