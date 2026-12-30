# Principal elements and geometric component classes

Let $J$ be the restricted centralizer with Frobenius $F$, principal subgroup $P$ and boundary $\partial a=a/F(a)$. Let $p$ denote the surjective localization in the direct sum of the local coinvariants, with kernel $\partial J$ as proved in `RestrictedCoinvariants`. This module reduces the principal image condition to a geometric quotient and a comparison at single places.

## Passage to components

Consider equivariant surjections $J\xrightarrow{\pi} Q\xrightarrow{c} C$ of commutative groups, with actions $F,\sigma,s$. Assume

* $\ker\pi=P\cdot K$ for a product level $K$ in $J$,
* each element of each local level is a local boundary,
* each element of $\ker c$ has the form $b/\sigma(b)$.

The local condition gives $p(K)=1$ by testing every coordinate. Then `componentClass_ker` identifies the kernel of $J\to C/(1-s)C$ with $P\cdot\partial J$.

Indeed, suppose $c\pi(a)=x/s(x)$. Lift $x$ to $t\in J$ and divide $a$ by $\partial t$. The new image in $Q$ lies in $\ker c$, so it equals $b/\sigma(b)$. Lift $b$ to $u\in J$ and divide once more by $\partial u$. The result belongs to $\ker\pi$, which lies in $P\cdot\partial J$. Multiplying back proves one inclusion. Principal elements and boundaries both map to the identity, proving the other.

## Local computation of the class

Suppose $q:J\to B$ has kernel $P\cdot\partial J$, with $B$ written multiplicatively, and $f_v$ maps each local coinvariant group to the additive version of $B$. Suppose $q$ agrees with $f_v$ after localization of every adele supported at $v$. Then `principal_image` gives

$$
 p(P)=\ker\left((x_v)_v\longmapsto\sum_v f_v(x_v)\right).
$$

To see this, `total_eq` proves agreement with the sum on every adele by induction on its finitely supported tuple of classes. A single class is lifted by a representative at its place and the identity elsewhere. Dividing the adele by this lift removes the indicated summand. The zero tuple gives a boundary and hence a trivial value. Finally pull back both subgroups along $p$, using surjectivity and the kernel formulas. No convergence of an infinite product of local values is required.
