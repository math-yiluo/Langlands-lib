# The anti-genuine indicator on a lifted level

The local calculation here supplies a trace factor for the covering units in the spectral comparison of Flicker and Kazhdan (1986, §20). Let $L$ be a compact open subgroup of $Y$, let $j:A\to Y$ be a homomorphism from a finite commutative group, and let $\varepsilon$ be a character of $A$. The Schwartz–Bruhat test `kpTraceLevelIndicator` is

$$
\sum_{a\in A}\varepsilon(a)\,1_L(j(a)x).
$$

It is $|A|$ times the anti-genuine projection of the subgroup indicator. When $\varepsilon$ is injective, `kpTraceLevelIndicator_eq` identifies it with any `kpTraceLevelUnit` for $\varepsilon^{-1}$. At a zero of the unit no translate lies in $L$. At every point of $L$ only the identity term contributes, since any other contributing term would force its coefficient character to equal one. Covariance then gives equality everywhere. `kpTraceLevelUnit.change` transports the three defining properties across compatible group and coefficient isomorphisms.

For an admissible representation on which $j(a)$ acts by $\varepsilon(a)$ and whose $L$-fixed subspace has dimension one, the distribution character on this test equals $|A|\mu(L)$. The proof applies `distribution_antiGenuineProjection` and `Character.distribution_subgroupIndicator`. The resulting factor stays nonzero after multiplication by any nonzero scalar because $L$ is nonempty, open and compact and $\mu$ is Haar.
