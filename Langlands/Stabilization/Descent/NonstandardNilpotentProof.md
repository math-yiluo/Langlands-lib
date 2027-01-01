# Preserving nilpotent support by a common cutoff

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.5.6 (4)–(5), p. 698, restrict transport of stable geometric
distributions to those with nilpotent support. The theorem
`nonstandardNilpotent` proves the [support statement](NonstandardNilpotent.md)
in the algebraic dual of the stable test quotient. It assumes the
quotient isomorphism of (4) and the common parameter hypothesis.
Identifying the geometric distributions inside this dual is a separate
question.

Let $p$ and $q$ be the two real parameters. If the closed support of
$f$ misses the nilpotent cone, its image under $p$ is compact and
misses zero. Subtract a smooth bump centered at zero from $1$, with
outer radius small enough to miss this image. The resulting $\chi$
is one on the image and zero in a neighborhood of zero. Consequently
$(\chi\circ p)f=f$. On either Lie algebra the pullback hypothesis
gives smoothness of the multiplier, which at a finite place means
local constancy. Multiplication preserves compact support. Continuity
of the parameter gives a neighborhood of each point of the cone
where the product vanishes, so even its closed support misses the cone.

Choose a matching $g$ by representing the transported quotient class.
On a fixed row with common parameter $c$, the quotient integrand on
each rational orbit gains the constant factor $\chi(c)$. It factors
out of the integral, the discriminant normalization and the stable
sum. Cutting both tests therefore preserves matching. This gives
a match supported off the other cone. The same argument works in
the reverse direction.

Write $Q_1,Q_2$ for the quotient maps and $e$ for the equivalence
on test quotients. For a matching pair, $e(Q_1 f)=Q_2 g$, so
\[
  (d\circ e^{-1})(Q_2 g)=d(Q_1 f).
\]
When $g$ is supported off the second cone, choose $f$ supported off
the first. Then the right side vanishes for $d$ in the first `nilDual`.
Thus $d\mapsto d\circ e^{-1}$ takes values in the second `nilDual`.
Composition with $e$ gives the inverse by the other direction of the
support result. Every quotient class on the second side has a
representative and a matching test on the first, so the displayed
evaluations determine this equivalence uniquely.
