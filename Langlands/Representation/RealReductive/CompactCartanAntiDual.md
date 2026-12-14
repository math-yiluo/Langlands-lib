# The algebraic Hermitian dual

Given a representation $d$ of the complexified Lie algebra on $V$, `antiDualLieAction` acts on the space of conjugate-linear functionals by
$$ (d^h(X)f)(x)=-f(d(\overline X)x). $$
Here the bar is conjugation for the real Lie algebra. The bracket identity for conjugation follows by tensor induction. The two conjugations in the formula make the action complex-linear in $X$, and the minus sign compensates for the reversed order of composition.

This internal construction converts a linear intertwiner $B:V\to V^h$ into an invariant Hermitian pairing by taking the average of $B(x)(y)$ and $\overline{B(y)(x)}$. The first argument is linear. Applying the intertwining identity to both terms and using involutivity of conjugation gives the skew relation in `IsInvariantHermitian`. Neither positivity nor nondegeneracy is assumed.
