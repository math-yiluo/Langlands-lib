# Splitting the finite-index induced representation

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.2.4, pp. 329–330, induces a representation of the
smaller Levi extended across the ambient center to the larger Levi.
`CoinducedSplittingStatement` isolates the semisimplicity and evaluation
steps in that decomposition.

Let $N$ be an open normal subgroup of finite index in a topological
group $H$. For an irreducible admissible complex representation $\sigma$
of $N$, take the function model $Q$ of coinduction, with
$f(nx)=\sigma(n)f(x)$ and action by right translation of the argument.
There are finitely many cosets, and no support restriction or modulus
factor is needed here.

Then $Q$ is admissible and semisimple. Its restriction to $N$ has
composition length $[H:N]$. It is possible to write $Q$ as a nonempty
finite internal direct sum of irreducible admissible $H$-representations
(`SimpleSummand`). On each, evaluation at the identity maps onto the
space of $\sigma$.

This derived lemma does not assume a cyclic quotient or assert that
the summands are inequivalent. The integer $[H:N]$ counts the length
after restriction, including any multiplicities.
