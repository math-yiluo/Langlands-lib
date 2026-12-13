# The facet lies in the adjacent closed chamber

This is a geometric step in real-root descent for the estimates in Knapp, *Representation Theory of Semisimple Groups* (1986), proofs of Theorems 12.6 and 12.26(a), printed pp. 434–436 and 462. The argument here uses the central kernel of the rank-one fixed algebra to compare the chambers.

Let $P$ be a real root triple for $α$ and take the inverse Cayley Cartan. `inverseCayleySplitVector` sends a split vector annihilated by $α$ to the same Lie algebra vector in the new split space. A Cartan element fixing the real root belongs to the new Cartan subgroup since it fixes both opposite root vectors.

At a rank-one wall point for $±α$, no real root on the new Cartan can have character one. Otherwise, its positive root vector belongs to the fixed algebra. The common Cartan kernel is central in that algebra, so the real root vanishes there. Its real part also vanishes on the remaining compact direction. Applied to the coroot this contradicts normalization.

Now take the generic compact factor $l$ and a relative interior point $Z$ as in `FixedCartanFacet`. Assume the zero group is the whole group. On the adjacent Cartan allow a further compact exponential shift of $l$ to $m$. Every fixed real root at $m$ is fixed at $l$ and has nonzero evaluation on $Z$, since vanishing would make it fixed at $l\exp Z$. The same holds at every $Z+sY$ for $s\ge 0$ and $Y$ in the closed facet, as these points remain in its relative interior. If a fixed real root is positive on $Z$ and negative on $Y$, solving the linear equation for a zero gives a contradiction. This proves `inverseCayleySplitVector_nonneg`.
