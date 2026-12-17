# Connected signs and restriction of tempered packet distributions

`Langlands.Endoscopy.Generic.connectedDistribution` proves
[`ConnectedDistributionStatement`](Connected.md). The proof uses the two
finite quotient comparisons in `Packet` and the definitions of the
[character sums and support condition](../ECR/Distribution.md).

## Representatives

Write $p$ for the projection onto the full quotient, $d$ for dimension
parity and $A^+=\ker d$. Outside the even orthogonal case the proposed
map is the identity, so it suffices to represent every full class by a
connected sign. For odd special orthogonal and unitary groups any lift
along $p$ works. In the symplectic case $d(z)=1$, so
[`spComparison`](../Packet/SpComparison.md) gives a surjection from the
symplectic quotient. Its proof adjusts a representative $s$ to
$s+d(s)z$, which lies in $A^+$ and has the same projection. Lifting a
preimage in the symplectic quotient to $A^+$ therefore gives the required
sign.

In the even orthogonal case $d(z)=0$. The equivalence in
[`evenComparison`](../Packet/EvenComparison.md) is `evenMap` with values
in the kernel of the descended determinant. Injectivity follows by
extensionality in that kernel. Each class of `SOEven` has a representative
in $A^+$, and conversely each connected sign lies in $A^+$ and defines
such a class. In both directions `evenMap` sends the class to the
projection of the representative.

For any presentation $q$, its image condition gives a connected sign
$s$ with $p(s)=q(x)$. If $x\ne 0$, injectivity gives $q(x)\ne q(0)=0$.

## Character sums

Fix the test $f$ and put $m=[G:G^\circ]$. The definition of `Kind.index`
gives $m=2$ for the full even orthogonal group and $m=1$ otherwise, so
$m$ is nonzero in $\mathbb C$. For $p(s)=q(x)$ and $s_\psi=0$ the
argument of each full packet character is $q(x)$. Clear the denominator
$m$ in `distribution` and use `Fintype.sum_fiberwise` on the given map
$\rho$ of occurrences. For each connected occurrence $a$, compatibility
of the pairings and then `RestrictsAt` give

$$
\sum_{\rho(d)=a} R_d(q(x))\,\Theta_{R_d}(f)
= Q_a(x)\sum_{\rho(d)=a}\Theta_{R_d}(f)
= m\,Q_a(x)\theta_a.
$$

Here $R_d$ and $Q_a$ in the weights denote the pairings, and
$\Theta_{R_d}$ is the character of the label at $d$. The sum counts
all occurrences, including those with repeated labels. Summing these
equalities gives the normalized weighted identity. At $s=x=0$ each
additive character takes value one, giving `connectedValue` equal to
$\sum_a\theta_a$.

For support, in the even orthogonal case a connected sign belongs to
$A^+$. The test vanishes outside the identity component by its defining
property, and the hypothesis of the other support implication is
impossible. The support condition imposes no further requirement in the
other cases. Character restriction at $f$ remains a hypothesis throughout.
