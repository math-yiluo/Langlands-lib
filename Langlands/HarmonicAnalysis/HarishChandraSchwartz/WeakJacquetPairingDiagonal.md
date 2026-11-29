# Diagonal form of the weak Jacquet pairing

`WeakJacquetPairingDiagonalStatement` takes stable pairing data `D` and a smooth
complex representation `ρ` satisfying `D.Admits`. This supplies stable evaluation
duality and the surjectivity and kernel conditions for the canonical Jacquet lifts.
The Levi `D.M` is nonarchimedean and weakly locally compact, and every open subgroup
of `D.M` contains a compact open subgroup.

The ordinary quotient of `ρ` and the opposite quotient of its smooth contragredient
use reciprocal half-modulus twists, given by `inverseHalfCharacter δ` and its inverse.
Both full normalized Jacquet actions are admissible. The unitary projections select
the generalized weight spaces whose characters have norm one along the supplied
homomorphism `j` into the center of `D.M`.

The statement takes a bilinear form `b` satisfying `D.IsStablePairing` and equivariant
identifications of the two unitary parts with a finite product of pairwise inequivalent
irreducible admissible representations and with the product of their smooth duals.
For these fixed identifications and pairing, one family of complex scalars gives the
sum of component coefficients for every pure tensor and every Levi element. This
is the diagonal comparison in Waldspurger, *La formule de Plancherel pour les groupes
p-adiques, d’après Harish-Chandra*, V.1.1 (2), printed pp. 289–290.

`weakJacquetPairingDiagonal` pulls the stable bilinear form back through the inverses of the
supplied equivalences and the inclusions of the unitary parts. The stability of `b` and
`D.Admits` give invariance by `IsStablePairing.map_normalizedAction`.
`multiplicityFreeInvariantPairing` gives the diagonal form on the products. Equivariance
sends the translate of the ordinary Jacquet vector to the coordinatewise translates, giving
the formula at the specified Levi element.
