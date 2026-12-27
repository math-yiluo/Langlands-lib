# Geometric Aubert operators for the mixed comparison

`AllOperatorsStatement` is an internal reduction for the two comparisons in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, §7.6(c), Lemmas 7.6.1 and 7.6.2.
It concerns two inputs to the mixed transfer argument, `MixedAllSource.AtZero`
and `MixedAllCommon.ModelsAt`.

Assume `TerminalDeterminantStatement`. Fix a table with geometric operators `T`
and use their duality `J`. Suppose the rational groups at degree zero outside
the full even orthogonal case have just one point. Then at every degree-zero
key the dual fixes every class and its sign is one. The full orthogonal endpoint
is part of `T`. For a connected chart with one point, even its split torus has
only one point, so the split rank and the number of simple roots are zero.

Assume also that the dual on each positive-degree full even orthogonal extension
chart is onto. Let `y` and `x` have the same group and determinant actions in
the sense of `HasDetAction`. Require regularity of the Haar measure at `y` when
its group is full even orthogonal of positive degree. Then the models of `T`
compute the virtual distributions, the dual is onto on all groups, and one can
choose determinant actions at `y` and `x` intertwined by the dual followed by
transport, with unchanged sign at `y`.

The reduction uses involutivity on connected charts. On an extension chart the
restriction to the identity component is unchanged up to isomorphism under
determinant twist, so the terminal degree is the same. This gives the sign
comparison and permits the use of a single terminal functor and correction
character in the determinant theorem. The statement leaves the surjectivity
of the positive-degree extension duals as an input.
