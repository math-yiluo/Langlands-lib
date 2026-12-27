# Local norms of transported divisor coefficients

In Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations*, §3.8, pp. 57–58, localization of the
reductive cocharacter group uses the formula of §3.7. This module checks
the norm condition for that formula with coefficients possibly having
torsion.

`Index.transported` sends each coefficient above \(v\) to the chosen
position \(\dot v\) using the chosen transporter, and sums these values.
`Index.mk_transported` identifies its class modulo the local augmentation
relations with localization. `Index.placeNorm` sums the local Galois
action through the decomposition homomorphism at the given finite level.

`Index.divisorNorm_at_dot` identifies the \(\dot v\) coordinate of the
global norm with the local norm of the transported sum. For a divisor
at \(\dot v\), precisely the stabilizer contributes, and the inclusion
of the finite local group enumerates that stabilizer once. For a divisor
at a different position above \(v\), invariance of the norm under
translation reduces the computation to the chosen position. Other
orbits contribute zero. Additivity then gives the identity on divisors.

Consequently `globalNorm_local_representatives` finds a single splitting
level at which every localization of a global norm-zero class has a
representative of local norm zero. The comparison with the absolute
orbits uses equality of the local augmentation groups at splitting levels.
Outside the finite set of base places the proof takes zero.
