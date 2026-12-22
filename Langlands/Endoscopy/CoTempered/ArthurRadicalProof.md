# Haar comparison on the opposite quotient

`ReflectionAdjoint.arthurRadical` proves `ArthurRadicalStatement`.
The disjointness of $N$ and $U$ implies that two points of $N$ defining the
same coset are equal. The identity on representatives therefore descends to
a continuous inverse for the projection $q$. Define $dn$ by pushing $\xi$
forward along this inverse homeomorphism. Then $q$ preserves measure, so
$dn$ is nonzero. Right translation commutes with $q$ and hence with its
inverse. This gives right invariance of $dn$, which is finite on compact
sets by the homeomorphism.

The additive chart supplies local compactness and second countability of
$N$. By `MainDiagram.radicalMeasure`, the product in that chart defines a
two-sided Haar measure $\rho$. The image of $dn$ under inversion is left
invariant and finite on compact sets, so Haar uniqueness writes it as
$c\rho$. Inverting again expresses $dn$ as $c$ times the image of $\rho$
under inversion, which is itself left Haar by right invariance of $\rho$.
Since $dn$ is nonzero, $c\ne 0$. This proves left Haar for $dn$.

Composing $q$ with the two measure-preserving maps to the Weyl quotients
gives the required projections on representatives. Finally, the box
criterion of `radicalMeasure` applied to $dn$ gives exactly `ArthurBox`
since the mass of a set under $dn$ is the $\xi$-mass of its image under $q$.
