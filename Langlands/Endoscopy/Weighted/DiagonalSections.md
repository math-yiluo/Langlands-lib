# Interpolation on the two marked fibres of the diagonal pencil

Work over the finite base field of a diagonal pencil. A section of degree
$m$ is a pair of functions on its rational charts, ordered with $y=1$
first. On the overlap, the second function is the first transported to
the second chart and multiplied by the $m$th power of its parameter.
This is the transition for the pullback of $\mathcal O(m)$ from the
parameter line. The two transition maps are inverse and the parameters
have product one after transport, so this relation is symmetric under
exchange of the charts. It cuts out a linear subspace `sections m`.
The deck transformations preserve this subspace because they commute
with the transition and fix both parameters.

For prescribed functions $x$ and $y$ on the two patches and natural
numbers $N,M$, `eventually_sections` gives, for every sufficiently large
$m$, a section whose components agree with $x,y$ modulo the respective
parameter powers $t_1^N,t_2^M$. Indeed, transport the restriction of $x$
to the opposite overlap. Since this is the localization at $t_2$, some
power $t_2^d$ clears its denominator, giving a function $a$ on the
opposite patch. For $m\ge d+M$, use $a t_2^{m-d}$ as the second component.
It vanishes modulo $t_2^M$. Extend $y$ in the other direction in the same
way with vanishing order $N$, then add the two sections. This construction
uses the concrete overlap localizations of `DiagonalTransition` and
works on the full fibres, including their prescribed thickenings.
