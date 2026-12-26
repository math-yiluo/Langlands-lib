# Regular and central vectors in geometrically aligned groups

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
pp. 153–155, uses a central summand and a regular Lie class when passing
between the cover and the ambient group. This module gives two criteria
in toral coordinates for use with `LeviPreimage.Aligned`.

`DiagramPinned.centralLieMap` takes the scalar extension of the central
cocharacter lattice into the Lie algebra over the splitting field. It
uses the linear map of toral coordinates followed by the tangent map of
the pinned torus. `centralLieMap_lie` proves that its image brackets to
zero with the entire Lie algebra. For a split pinning each weight space
lies in the kernel of the adjoint operator. The zero weight has zero
differential, and any other weight occurring is a root, killed by a
central cocharacter. The weight spaces span, and the Lie equivalence
for base change preserves the bracket. For a rational central parameter,
`central_of_toral` uses `DiagramLieCoverClass.central_eq` and transports
the vanishing bracket to the second ambient group.

`regularTorus_of_toral` works in characteristic zero with an algebraic
closure. A rational point of a regular toral class has full maximal
torus centralizer by `regularToralStabilizer`. After extending scalars
and conjugating to the chosen tangent vector the discriminant is the
product of root values by `GeometricLie.discriminant_toral`. Regularity
makes this product a unit, so the rational discriminant is nonzero.
`regular_of_toral` transports both conclusions along the alignment.
