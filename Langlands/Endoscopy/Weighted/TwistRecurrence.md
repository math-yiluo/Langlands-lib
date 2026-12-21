# A separable recurrence for the action of a twisted semisimple point

Let $G$ be connected reductive over a field $F$ of characteristic zero,
with affine, locally finite type structure map. Choose an automorphism
$\theta$ of $G$ with a positive power inner over $\bar F$. Let $s\in G(F)$
represent a twisted semisimple point, so $\sigma=\operatorname{Int}(s)\theta$
preserves a geometric Borel pair. These are the concrete hypotheses
`FiniteGeometricOuterOrder` and `TwistedSemisimple` used here. They are
motivated by Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, I.1.3, p. 5 and I.1.5, p. 8.

For every algebraic matrix representation $\rho$ of $G$ over $F$,
`TwistRecurrenceStatement` asserts the existence of a monic separable
$q=\sum_i q_i X^i\in F[X]$ with $q(0)\ne 0$, $q(1)=0$, and
$$
   \sum_i q_i\rho(\sigma^i(g))=0\qquad (g\in G(F)).
$$
The same identity at $\sigma^j(g)$ gives the recurrence at every shift.
The extra root $1$ allows the constant sequence in addition to matrix
entries, even for a representation of dimension zero.

This is a derived algebraic step for realizing the centralizer action in
finite dimension in the setting of II.1.5, pp. 194–195. The reason for
separability is that some positive power $\sigma^d$ acts by conjugation
by a point of the torus in the preserved pair. Over $\bar F$, in a weight
basis the corresponding action on matrices multiplies entries by ratios
of nonzero weights evaluated at that point. One can take a polynomial
with roots these ratios and $1$ by multiplying the distinct minimal
polynomials over $F$. Substitution of $X^d$ preserves separability since
the roots are nonzero and $F$ has characteristic zero. This module states
the recurrence without proof.
