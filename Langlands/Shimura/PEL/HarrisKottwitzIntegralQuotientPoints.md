# Points of the integral Harris normal-level quotient

For a represented fine level normal in a sufficiently small coarse level,
`IntegralRepresentation.coarsePointClass` forgets the fine level of a represented
point. It commutes with pullback. Equal coarse classes become equal in the quotient
because on each connected component the two fine classes differ by a deck
translation. The quotient identifies the corresponding translated maps.

The quotient structure morphism descends the fine structure morphism, which is
deck invariant. `IntegralRepresentation.quotientPoint` sends each coarse class
to a point of this quotient. Pass to a finite étale surjective test on which the
class lifts to the fine level, compose the corresponding point with the quotient
projection, and descend the composite by the effective epimorphism property.
The two pullbacks to the kernel pair have the same coarse class, so their quotient
maps agree.
