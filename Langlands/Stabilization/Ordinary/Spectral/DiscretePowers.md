# Simultaneous powers on the components of the discrete trace

This derived construction for Arthur, *A stable trace formula III*, §4, pp. 44–46, gives the tests for varying archimedean multipliers in the ordinary `DiscreteSystem`. A level $L$ fixes the set of places and the spherical data in every component. The finite product `Tuples L` consists of ordinary ambient tests with the outside support and right invariance conditions of `ambientLevel` in each component.

An `Operators D` gives one archimedean linear operator per component, with the test preservation property. The linear map `transform L P n` applies the $n$th powers on the ambient groups and takes the level representatives of the centrally projected norm-one restrictions. The closedness required for the representatives follows from `DiscreteCoverage.closed` for the given central torus. At exponent zero the result is `input L`, independent of the operators. `adelic_transform` identifies each adelic extension.

Under refinement, `Enlarges.ambient_mono` follows by projecting the outside support condition to the smaller complement and embedding right translations back into the original outside group. Thus one may keep the same tuple of functions. Injectivity of the adelic extension and the formula for `adelic_transform` prove `transform_enlarge`, so the powers commute with refinement on these tuples.

`eventually_input` starts with any $g$ in the central test space of $L$. For every sufficiently large finite set $V$ there is a refinement $M$ with place set $V$ and a tuple $f$ at $M$ such that
$$
\operatorname{input}_M(f) = \operatorname{enlarge}_{L,M}(g).
$$
The proof lifts each component of $g$ to the norm-one group and uses surjectivity of restriction to choose an ambient lift. By finiteness of the component set, `eventually_ambientLevel` applies simultaneously. `eventually_discreteLevel` supplies a refinement with the prescribed spherical and torus data. Its component levels agree with those for the ambient lifts because both the place sets and the outside subgroups agree. The identity follows after adelic extension from the defining properties of the lifts. This choice of $M$ and $f$ works before choosing the operators or the exponent. The result does not claim that the positive powers are independent of the ambient lifts as functions.
