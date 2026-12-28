# Twisted centralizers and regularity of the tangent parameter

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.1, p. 147, starts with a target regular relative to the ambient twisted group. Section 5.3, p. 151, uses regularity for the descended Lie parameter. This module supplies an intermediate implication for that passage.

`DiagramOriginalPinning.AmbientRegular` asks that at **every** lift on the original geometric torus whose quotient maps to a conjugate of the target, the geometric points of the twisted centralizer commute. The centralizer is taken in the ambient group. Its points are the fixed points of the pinned action followed by conjugation by the lift. The condition allows an empty set of lifts.

`fixed_le_torus` works over an algebraically closed field of characteristic zero. The sum of positive coroots gives a regular cocharacter fixed by the pinned automorphism. Translation by a torus point preserves this property. Each fixed group point therefore commutes with all points of the cocharacter image. Density for the multiplicative group turns this into an equality of morphisms. The centralizer of this regular cocharacter is the maximal torus. The smooth fixed group is reduced, so the resulting containment on geometric points gives containment of subgroup functors.

`AmbientRegular.toral` applies this argument to the automorphism supplied by `Lift`. Taking tangent spaces gives the inclusion of the fixed subspace in the image of the torus Lie algebra, precisely `ToralRegular`. Only commutativity of fixed points and the group part of the lift are used in this argument. The proof does not assume finite order of the translated automorphism.
