# Apartment action and grade filtrations of a common motion

`HeckeMotionStatement` collects the action properties needed to use the
permutation group of [FacetIwahoriHecke](FacetIwahoriHecke.md) in a single
chart. It is an internal consequence to be established from the chart,
transport, and lift definitions. The translation factor occurs in
`Transport.Indexes`. The conditions on walls and grades relate the wall
arrangement defining length to `Transport.Sends`.

Let the chart realize the transport and let $v_0$ be a position. Every
common motion $n$ is a product $a p$ in which $p$ fixes $v_0$ and $a$ acts
on positions by the translation $n v_0-v_0$. There is no additional
assertion of lattice membership for that vector.

Given coordinates and a rational point lifting $n$, at each position $v$
there exist additive equivalences of all grades from $v$ to $n v$ which
respect every filtration cut, with the second position $y$ replaced by
$n y$. The image of every wall is a wall. On positions the motion preserves
and reflects regularity and the same-alcove relation. The assertion is
conditional on a lift for these conclusions and does not assert that such
a point exists.
