# One-sided traces from sector values

The derivative comparison in the real cuspidal germ argument of
Mœglin–Waldspurger, vol. 1, I.5.2, proof of (3), pp. 122–123 motivates
this calculation on the original Cartan. It is a sufficient condition for
the `Trace` hypothesis in the simple-wall jump calculation. All names
below are in `Langlands.Endoscopy.GeometricTransfer.Cayley.Wall`.

Fix a wall $L$ and a test $F$ for it. Let $M$ map the Lie algebra of the
original Cartan in the zero group linearly into a real normed space $U$,
let $v\in U$ and $a\in\mathbb C$. `Side F l M v a f` requires that, for
each sufficiently small positive $t$, eventually as $r$ approaches along
$l$, the invariant integral of $F$ in exponential coordinates at $s(t)$
agrees with
$$
 Z\longmapsto a f(tv+MZ)
$$
on a neighborhood of $rT$, where $T$ is the chosen normal. The neighborhood
can shrink with $r$ and $t$. `Faces F M v a f g` uses this condition for $f$
on the positive side and $g$ on the negative side with common $M,v,a$.

If $l$ tends to zero and $f$ is smooth at zero, `Side.limit` recovers
the normal limit of every directional derivative word. For a tuple $u$
of length $n$ the limit is $a D^n f(tv)(M\circ u)$ for all sufficiently
small positive $t$. Indeed $f$ is then of class $C^n$ at $tv$. In the
exponential chart, locality of iterated directional derivatives gives the
formula for the word in the indicated neighborhoods. Continuity at zero
of the word of the affine pullback gives the limit. The change of
directions follows by `Cayley.line_affine`.

`Faces.trace` takes the difference of these limits for $f,g$ smooth at
zero. In order zero, `Faces.bounded` bounds the resulting reference jump
by continuity at zero of $a(f(tv)-g(tv))$. If $M$ is surjective and $a$
is nonzero, `Faces.words` converts a proof of membership in `B.Word x`
for each trace of $F$ into the same conclusion for every directional
derivative difference of $f$ and $g$ at $tv$. It lifts the tuple through
$M$ and multiplies by $a^{-1}$. The value formulas and the inclusion
of all traces in `B.Word x` are separate hypotheses of this last step.
