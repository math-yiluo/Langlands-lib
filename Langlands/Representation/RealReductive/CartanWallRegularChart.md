# Regularity near a rank-one Cartan wall

This gives local regular domains for the comparison of Cartan numerators in the argument of Knapp, *Representation Theory of Semisimple Groups* (1986), pp. 434–436 and 462. The proof here derives the domains from root characters and the fixed Lie algebra.

`IsCartanWallChart` asks that every root with character one at the base element vanish on the image of the tangent map and be nonzero on the normal. For a theta-stable Cartan with zero group equal to the full group, the discriminant is nonzero at all sufficiently small chart displacements with nonzero normal coordinate. Indeed, roots with character different from one remain harmless by continuity. For the other roots, the exponential can equal one near zero only at zero, which the normal coordinate excludes. Finiteness makes the neighborhood uniform in the roots.

On the split side the condition follows from the rank-one hypothesis and the coroot value. On the adjacent side, a root vector whose character is one has both real components fixed by the wall element. The common Cartan kernel is central in the fixed algebra, so the root vanishes there. The adjacent Cartan is spanned by that kernel and the compact direction. Since the root is nonzero it must detect the compact direction. This gives `isCartanWallChart_compact`.
