# Simultaneous normalization at the simple roots

Take split pinnings $p,q$ over fields $K,k$ with an isomorphism $\varphi:K\to k$
and a homomorphism $f$ of the respective groups of rational points. At simple
indices $i,j$, `SimpleRootImages` requires that $f$ sends the normalized
positive unit point at $i$ into the root subgroup at $j$, sends the opposite
root subgroup into the opposite root subgroup, and carries the coroot points
according to $\varphi$.

Over algebraically closed fields of characteristic zero, suppose these
conditions hold for each source simple root and its assigned target simple
root. Given `KostantRootMaps` on the target, `exists_comparison` produces one
point of the source pinned torus. Precomposing $f$ by conjugation by this
point gives `SimpleRootComparison` at every assigned pair. In particular
`SimpleRootComparison.map_tits` then identifies the representatives.

## Nonvanishing and choice of the torus point

For any abstract rank-one data, consider a homomorphism on the point group
whose value on the coroot at $4$ is nonidentity. If it killed the positive
point at one, the Weyl representative $w(1)$ would map to the image of
$x_-(-2)$. Since $w(1)^4=1$, the image of $x_-(-8)$ would be trivial.
Conjugation by the coroot at $2$ then kills the image of $x_-(-2)$ as well.
But $w(1)$ inverts the coroot, so its trivial image would force the image
of the coroot at $4$ to be trivial. The target coroot at $4$ is nonidentity
because the root evaluates to $16$. This argument applies to the normalized
linked pair on the source followed by $f$, and to the target pair via its
binary big cell relations.

In a linked parametrization of the target positive root subgroup, let the two
nonzero coordinates be $x$ for the image and $y$ for the desired point.
Choose a square root of $y/x$ and transport it back to $K$. Conjugation by
the source coroot at this value realizes the desired change. On the positive
point, only the simple character value of the conjugating torus point matters.
`torus_values` realizes any simultaneous prescription of these values by
multiplying cocharacters. Linear independence gives cocharacters dual to the
simple roots up to positive integer multiples, and algebraic closedness
supplies the necessary roots of units. Conjugation by the resulting torus
point preserves the opposite root subgroups and fixes the coroot points.
