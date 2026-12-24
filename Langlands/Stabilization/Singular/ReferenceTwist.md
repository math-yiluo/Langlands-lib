# Inner identifications for a new reference element

This gives the geometric comparison in Kottwitz, *Stable trace formula:
elliptic singular terms* (1986), §6.8, p. 384. Write $J$ for the reference
group, $P$ for its derived group, and $x,x'$ for rational elements of $J$
conjugate over $\bar F$. `Reference.datum` changes the reference point and
its represented centralizers, keeping the ambient inner identification fixed.

There exists a point $p\in P(\bar F)$ carrying $x$ to $x'$. For every such
point one obtains inner identifications $\varphi$ of their centralizers in
$P$ and $\theta$ of their centralizers in $J$. They give the two squares
of `ObstructionTransportStatement` with the identity on $J$.

The restriction to the centralizers in $P$ acts on every geometric test by
conjugation by $p$. Its Galois discrepancy at $\sigma$ is represented by the
point $v_\sigma$ of the second centralizer mapping to $\sigma(p)p^{-1}$.
This fixes the order of multiplication in the cocycle comparison of §§2.7–8.
The construction uses the central product of the centre and the derived
group to obtain $p$, then restricts conjugation to the two stabilizers.
