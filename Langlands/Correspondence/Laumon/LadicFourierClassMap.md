# Reduction of the numerical Fourier bijection to the map on irreducible classes

`absolute_slopeSupport_eq_singleton` takes a continuous, finite-model,
irreducible representation of the absolute Galois group, with `ℓ`
different from the residue characteristic. The actual scalar-extended
Weil action is continuous and irreducible by the representative form of
Weil transport. The slope summands are then zero except at the last break,
where the summand is the full carrier. Irreducibility implies positive
rank, so dividing the rank-times-break Swan formula gives the sole
slope `sw(A) / rank(A)`.

`laumonLadicTwistBijection_of_classMap` is an implication with two
premises. The first premise is the Swan comparison
`TransportedLadicSwanStatement`, at the universes of the Laurent series
field, its separable closure and the representation carriers: the natural
Swan predicate `LadicHasSwan` of an irreducible class agrees with the
slope-weighted Swan conductor `ladicSwan` of its representatives. This
file assumes that comparison and does not prove it. The second premise
gives, over the Laurent series field of each finite field and for each
prime `ℓ` different from its characteristic, a self-map of
`IrreducibleLadicClassesByRank` together with injectivity, preimages for
all irreducible classes having a representative with slope support below
one, the Fourier rank and real Swan identities on a pair of
representatives, and equivariance for unramified twists. The conclusion
is `LaumonLadicTwistBijectionStatement` at the same carrier universe.

In the proof the Laurent series residue equivalence transfers the
hypothesis on `ℓ` to the residue field of the local field. The absolute
single-slope formula supplies the slope hypothesis of
`exists_ladicSwanRankShiftEquiv_of_twist`, which restricts the class map
to the fixed-Swan strata using the assumed Swan comparison.

The implication uses Laumon (1987), (2.1.2.4)–(2.1.2.5), p. 152,
for the slope and Swan conventions and Théorème (2.4.3)(i) b)–c), p. 163,
for the content of the rank, Swan and image laws. Henniart (1988), §4.3,
p. 510, uses the numerical formulas and the unramified twist compatibility.
The class map and its laws are hypotheses of the implication, and so is
the Swan comparison.

The registered sources are Laumon's *Transformation de Fourier, constantes
d'équations fonctionnelles et conjecture de Weil*, `laumon-1987-fourier-weil`,
and Henniart's *La conjecture de Langlands locale numérique pour GL(n)*,
`henniart-1988-numerical`.
