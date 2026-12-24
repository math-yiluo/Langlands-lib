# A common translation for the change of character

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, IV.1.2, p. 429, the inducing character on the fixed split
component determines the imaginary twist separating an elliptic triple
from its zero representative. A change of character as in IV.1.6,
p. 438, can move this representative. `MultiplierNormalizationStatement`
expresses that change in the height coordinates of `EllipticParameter`.

Let $A$ be `fixedSplit R B`. Assume that the twisted adjoint actions
are continuous and that the group height maps $A$ bijectively onto the
real coordinate space. The first assertion makes the real coordinate map
`Height.splitMap` a homeomorphism.

Write $\chi$ for the group character of a unitary multiplier $C$ from
$\omega$ to $\omega'$. There is a unique imaginary parameter $z$ with
the following properties. On $A$ one has
$$
\chi(a)=\exp\langle z,H(a)\rangle.
$$
The product $D$ of $C$ with the reciprocal of the height multiplier
for $z$, defined by `Multiplier.removeShift`, has group character
trivial on $A$. For each lift $p$, its modification $q$ by $D$ is
elliptic with zero normalization if and only if $p$ is. For every
imaginary parameter $t$,
$$
C\cdot(p_t)=q_{t+z}.
$$
Here the dot denotes modification of both the inducing representation
and the point operator. The same $z$ works for all lifts for these
height coordinates and this multiplier. The statement concerns the
indices and arguments of the Paley–Wiener families. It does not estimate
their seminorms.
