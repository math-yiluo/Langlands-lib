# A derivative estimate on finite vectors controls the twisted trace

Fix a real reductive group with maximal compact subgroup $K$, and an element
$z$ of the complex enveloping algebra. For a Hilbert representation $\pi$ write
$d\pi(z)$ for its action on the smooth vectors, using the exponential chart
identification. A complex linear weight $W$ on a subspace $D$ satisfies
`FiniteSobolevBound` with constant $M$ if every smooth $K$-finite vector $x$
lies in $D$ and
$$\|W x\|\le M\|d\pi(z)x\|.$$
The condition allows a single controlling operator, for instance a power of a
shifted compact Casimir when the corresponding inequality is available.

`SobolevWeightStatement` assumes $M\ge 0$ and that the graph of $W$ is closed
in the product of the ambient Hilbert spaces. It gives two conclusions.

1. All smooth vectors belong to $D$. There is a bounded operator $B$ of norm at
   most $M$ such that $W x=B d\pi(z)x$ on all smooth vectors.
2. Fix a Haar measure and a smooth compactly supported test $f$. There is a
   nonnegative $b$ independent of the representation, the weight, the constants
   and the twist. For every **unitary** $\pi$ with finite $K$-multiplicities
   bounded by $C$ times the type dimension, and every bounded complex linear
   $T$, the operator $Y=W\pi(f)T$ is everywhere defined, bounded and trace class,
   with
   $$|\operatorname{tr}Y|\le \|T\| M\max(C,0)b.$$

This is a derived step toward Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, V.1.2, pp. 470–471, estimate (2). Factoring the
weight permits moving the derivative to the test and applying the uniform
trace pairing estimate of `MultiplicityTraceStatement`. Polynomial control
of the displayed factors with one common $z$ would give initial polynomial
growth for a spectral family. The estimate on the finite vectors of a specific
intertwining family is a separate input.
