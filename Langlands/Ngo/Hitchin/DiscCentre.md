# The reduced fibre of a coordinate disc

Write $D=\operatorname{Spec} k[[t]]$ and let $c$ be its constant coefficient
point. Given $b\colon D\to Y$, `FormalDisc.centre_cartesian` proves that
$c$ and the identity of $\operatorname{Spec} k$ present the pullback of $b$
along $b\circ c$. The only geometric hypothesis is that the restriction of
$b$ to $D_2=\operatorname{Spec}(k[[t]]/(t^2))$ is a closed immersion. This is
the truncation of length two in `FormalDisc.isClosedImmersion`.

Let $q\colon D_2\to D$ be the inclusion. Since $c$ factors through $q$ by a
closed immersion $i$, the centre $b\circ c$ is a closed immersion as well.
Its inverse image is therefore a closed subscheme of $D$, defined by an
ideal $I$. The map $c$ factors through this subscheme, giving one inclusion
of kernel ideals.

For the converse, `dichotomy` splits according to whether $t\in I$. If it
does, every series is equal to its constant term modulo $I$. The projection
of the fibre to $D$ then factors through $c$, giving the reverse inclusion.
If $t\notin I$, each element of $I$ is a nonunit and hence divisible by $t$.
The quotient is again a nonunit, since a unit quotient would put $t$ in $I$.
Thus $I\subseteq(t^2)$.

In this second case $q$ would factor through the fibre. The other projection
would give $s\colon D_2\to\operatorname{Spec} k$ with
$b\circ q=b\circ q\circ i\circ s$. Cancelling the monomorphism $b\circ q$
yields $i\circ s=1_{D_2}$. This would make $q=c\circ s$, contradicting
`cut_nonconstant` since $t$ has nonzero coefficient of degree one modulo
$t^2$. Equality of the kernel ideals now proves the pullback assertion via
`isPullback_of_isClosedImmersion`.
