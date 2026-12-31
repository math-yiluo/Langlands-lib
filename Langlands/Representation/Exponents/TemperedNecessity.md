# Analytic temperedness and normalized exponents

`isNormalizedExponentTempered_of_tempered` deduces admissibility and the closed
cone condition at every represented rational parabolic from
`IsTemperedModCenter` for one quotient Haar measure. It applies to the
representation itself and does not require irreducibility.

The proof adapts the dynamic contraction argument of `CasselmanNecessity`.
For a cocharacter defining the parabolic, its value at a uniformizer contracts
the dynamic radical and its inverse contracts the opposite radical, uniformly
on compact subsets. The open cell at the identity and uniqueness of opposite
factorization give arbitrarily small compact open subgroups with these Iwahori
contractions. Intersecting with the Levi gives subgroups inside any prescribed
open subgroup of the Levi.

Transport a generalized eigencharacter to the inverse-half-modulus twist on
ordinary coinvariants. For the single contracting element, the generalized
eigenvector yields an eigenvector with the same eigenvalue. The full ambient
center lies in the dynamic Levi. Thus the coefficient estimate
`Jacquet.norm_le_one_of_tempered_weakContraction` applies, using the same
point for both the weak and the strict contraction, and gives modulus at most
one.

A compatible presentation exists for the given maps. In every such presentation,
each standard cocharacter coming from the split component realizes the given
parabolic and Levi, with the prescribed geometric radical. The point tested
above is the lattice section of that cocharacter. Its eigenvalue has modulus
$q^{-\langle x,m\rangle}$, where $q>1$ is the residue cardinality and $x$
is the normalized real part. The bound therefore gives the nonnegative
pairing required by `TemperedChamber`.
