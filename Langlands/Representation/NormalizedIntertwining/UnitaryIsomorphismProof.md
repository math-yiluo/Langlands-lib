# Unitary isomorphism of normalized intertwining operators

`unitaryIsomorphism` proves `UnitaryIsomorphismStatement`, property (3) of
Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §I.1. For unitarizable
blocks with zero real gaps on inversions, there is a regular normalized
presentation at the given parameter, and every regular value is bijective.

The proof applies `unitaryIsomorphismReduction` to the normalized cocycle,
existence of unnormalized presentations and of inversion pair factors, and
adjacent unitary holomorphy.
To obtain the adjacent inverse relation, specialize `normalizedCocycle`
to two copies of the same adjacent swap. Together with `adjoint` this gives
adjacent unitary holomorphy by `adjacentUnitaryHolomorphy_of_adjoint_inverse`.
The reduction composes regular presentations for
adjacent exchanges. It uses the two inverse compositions to obtain
bijectivity at the specified parameter.
