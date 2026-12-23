# Real K-space transfer under a change of auxiliary extension

For the change of auxiliary data of Mœglin–Waldspurger, vol. 1, I.2.5,
pp. 38–39, fix an [identification of two real stable
spaces](RealStableGlue.md) and a system of norm charts, factors and
rational representatives for each space on every component of a
common real K-space.

`Component.Related` compares the absolute pinned determinants and
the zero-extended factors for a pair of regular indices, with multiplier
given by the identification. `RelatedRows` requires the covariance and
measure laws for the first system and, for every regular row of the
second system, a paired row of the first for which the comparison holds
on all components. By the [comparison for a single source](ArchAuxiliaryRows.md),
the contribution of each component changes by the same multiplier.
It factors out of the finite [K-space sum](KMatching.md).

Let $L,M$ be continuous test transfers for the two systems and assume
the second set of rows determines its stable quotient. Then gluing
after $L$ gives $M$, also with the given Haar coordinates. For a
distribution $\delta$ supported over the second semisimple set, its
pullback is supported over the corresponding first set. If the first
transfer has [support data](KTranspose.md) and the first stable
evaluations vary continuously, `comp_mem_auxiliary` proves that
$\delta\circ M$ has the prescribed geometric support on the K-space,
since it is the transpose of $L$ on that pullback. When both systems
have such support data and continuity, `transferGeom_auxiliary`
identifies the two transfers with dual Haar lines by the same formula.
