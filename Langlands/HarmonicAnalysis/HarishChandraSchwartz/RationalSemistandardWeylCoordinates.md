# Unitary coordinates for a compact Weyl lift

`WeylOrbits.conjugateUnitaryCoordinates` writes the pullback of unitary
characters along literal Levi conjugation in the canonical coordinates of the
two Levi models. A coordinate is evaluation at a point lifting a basis vector
of the valuation image. Pullback changes this point to its image under the
Levi isomorphism. In the other coordinates, evaluation at that image is an
integer Laurent monomial. The same argument with inverse conjugation gives a
monomial description of the inverse coordinate change.

`conjugateRepresentative_parameter` identifies the two literal twisted
representatives at corresponding coordinates. It uses equality of the
actions on the same carrier, since the target character is the pullback of
the source character. `conjugateParameterInducingEquiv` gives the
corresponding intertwiner with the identity vector map.

`mem_finiteSmoothFamilies_conjugateUnitaryCoordinates_iff` applies finite
smooth family transport by monomials in both directions. This gives the
parameter change for comparing the compact realizations of smooth orbit
sections in Waldspurger, *La formule de Plancherel pour les groupes
p-adiques*, IV.1 and VI.1.
