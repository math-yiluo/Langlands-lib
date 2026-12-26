# Finite levels of elliptic indices

This is a filtration for the compact type problem of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.3.4 (1)–(2), p. 461. The filtration measures the first appearance of a compact type in a family of representations. It can group several elliptic indices at one level.

`CompactTransfer.TypeExhaustion` is an increasing sequence $\Omega_n$ of finite sets of compact types that covers every irreducible type up to isomorphism. `LeviLevelsStatement` asserts that an exhaustion exists for every test space whose maximal compact subgroup is second countable. For any exhaustion, a test is of types in $\Omega_n$ on both sides for some $n$ if and only if both its left and its right translates span finite-dimensional spaces.

For the spectral assertion, let $G$ be a linear real reductive group of inner type with a pointed topological twisted space and a unitary character $\omega$. Fix a `LeviSection` with elliptic index set $J$ and an exhaustion for the smooth compactly supported tests on the twisted space. Use the compact models of the iterated normalized inductions in `LeviSection.models`, allowing every inner parabolic with the prescribed full Levi and both complex exponents to vary. `LeviSection.HasLevels` expresses the equivalence

$$
 r(j)\le n\quad\Longleftrightarrow\quad
 \text{some type in }\Omega_n\text{ occurs in some model at }j.
$$

There is a unique such $r:J\to\mathbb N$. Each sublevel set is finite, and $J$ is countable. These conclusions concern the ordinary compact actions, independently of the choice of a twisted intertwiner or a trace expansion.
