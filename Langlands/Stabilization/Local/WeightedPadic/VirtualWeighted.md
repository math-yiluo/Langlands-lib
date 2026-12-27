# Weighted characters on virtual tempered traces

`VirtualWeightedStatement` states a factorization and a level bound. Fix a
rational chamber system for a twisted Levi $\tilde M$ of $\tilde G$ over a
characteristic zero nonarchimedean local field. Use full lattice coordinates
for the Levi height and admissible characters on both groups. Let $J$ be a
weighted family in the sense of `RationalChambers.IsWeightedFamily`.

Write $t(\tau,s)$ for the ordinary twisted trace distribution of the imaginary
twist of $\tau$ by $s$. Its Haar measure is `M.D.dg`. The map
$$
 t(\tau,s)\longmapsto J(\tau,s)
$$
extends uniquely to a complex-linear map $w$ on `traceSpan M e` with
values in distributions on the ambient rational points, using `X.D.dg` for
the integrated action. Thus for every finite complex relation among the
$t(\tau,s)$, the same relation holds among the weighted distributions.

Given an ambient compact open subgroup $K$, there is a compact open subgroup
$H$ in the Levi such that for every $K$-biinvariant compact smooth test $f$
and every $x$ in `withoutFixed e H`, one has $w(x)(f)=0$. The space here is
the linear span of the traces $t(\tau,s)$ for which the underlying
representation of $\tau$ has no nonzero $H$-fixed vector. This choice of $H$
is uniform in $f$, the inducing representation and the parameter $s$.

## Mathematical origin

Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2,
§2.7 (1)–(3), pp. 39–40, gives additivity, vanishing for irreducible twisted
representations reducible on the group, and the zero-character criterion.
Apply that argument to the imaginary twists. On constituents irreducible on
the group, choose one twisted extension per underlying isomorphism class.
Every other extension in the class contributes a scalar multiple of its
trace, both ordinary and weighted, since the twisted operator occurs once
in each integrated action. In any finite relation one can multiply these
scalars by the coefficients of the relation before summing within each
class. Independence of the resulting ordinary traces (§2.5 (1)) forces
each scalar sum to vanish. This handles arbitrary complex coefficients
without imposing unitarity on a scalar multiple of the twisting operator.
Uniqueness follows from the generating set of the span.

For the second assertion see §6.4, pp. 134–135, especially the paragraph
following (8). Integration against a left $K$-invariant test has image in
the $K$-fixed vectors of the induced representation. Finitely many double
cosets for the inducing parabolic and $K$ suffice by compactness. Intersect
the Levi subgroups obtained by pulling the corresponding conjugates of $K$
back to the Levi. Values of invariant sections at the representatives are
fixed by this compact open intersection, since the modulus and height
twists are trivial there. This gives the bound on generators and hence on
their span. The same level then works under Fourier localization.
