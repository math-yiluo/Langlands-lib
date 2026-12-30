# Comparison maps in a family of pure forms

Let \(P\) be a [scheme of changes of representatives](PureTransport.md)
from \(p\) to \(q\). Write \(C,D\) for pure charts of the two forms
\(G_C,G_D\), with geometric comparisons \(e_C,e_D\) to the reference
group. `Transport.map` is a morphism

\[
   P.X \times G_C \longrightarrow G_D.
\]

Over a geometric test \(a\), at a parameter \(t\), `map_apply` characterizes
its value \(y\) on \(x\) by

\[
   e_{D,a}(y) = \operatorname{Int}(\pi(t_a))\, e_{C,a}(x),
\]

where \(t_a\) is the coordinate of \(t\) and \(\pi\) denotes projection
from the simply connected group into the reference group.

Use the right hand side followed by the inverse chart as a formula
on test schemes. Naturality follows from that of the charts and
coordinates. Under Galois action the two chart transitions introduce
conjugations by the projections of \(p_\sigma\) and \(q_\sigma\).
The coordinate transition identifies their respective composites with
the parameter conjugations. Thus the formula is invariant, and
[affine descent](InvariantFormula.md) supplies the morphism.

Reversing the direction inverts the coordinates on the same scheme.
`symm_map_apply` gives the reverse comparison by cancellation of
conjugations. These regular families allow parameters to vary with
the place when comparing two global forms with a common local form.
