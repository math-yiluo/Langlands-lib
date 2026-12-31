# Rational lifts across Levi components

Let $m:M\to G$ be a Levi embedding of multiple groups over a field $k$
of characteristic zero. Write $m_i$ for the component inclusion at $i$,
using the same index for the corresponding ambient component. Suppose
$x\in M_i(k)$ has strongly regular image in $G_i$. Take any component $j$
of $M$ and $y\in G_j(k)$ geometrically conjugate to $m_i(x)$ via the
ambient frames. Then there is $z\in M_j(k)$ geometrically conjugate to $x$
via the Levi frames such that $m_j(z)$ and $y$ are conjugate in $G_j(k)$.

`LeviFrameCoverageStatement` assumes `LeviCosetDescentStatement`,
`LeviGaloisCosetStatement` and `LeviRegularConjugacyStatement`. It is
an auxiliary result for comparing the finite stable sums under induction
in Arthur, *A stable trace formula I. General expansions*, §1, pp. 16–22,
(1.6)–(1.7). The frame cochain accounts for the change of rational form.
The conclusion concerns components indexed by $M$ and does not assert
that every ambient component occurs in this way.
