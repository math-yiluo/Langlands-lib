# Carrier transport of Henniart's candidate properties

For a linear equivalence `T : W ≃ₗ[ℤ] A` from a submodule of the unitary Weil
lattice to a submodule of the unitary supercuspidal lattice over a p-adic field
`K`, `LatticeMap.carrierPostcompose` composes `T` with the restriction of the
unitary carrier reindexing to `A`. Its domain is `W`, and its range is the
image of `A` under reindexing. The theorem
`LatticeMap.henniartProperties_carrierPostcompose` transfers the full
`LatticeMap.HenniartProperties K T` to this composite. Its five universe
parameters are those of `K`, the Weil carrier, the two automorphic carriers,
and the local-constant system.
[Supercuspidal lattice reindexing](../VirtualRepresentation/Supercuspidal/CarrierTransport.md)

The proof preserves the multiplicity pairing by induction on the first
finitely supported function, using equality of the transported coefficients.
It checks degree on generators, whose weights are their group ranks.
Generator compatibility follows in both directions from the basis bijection
and injectivity of the linear equivalence. For contragredients and twists by
modulus-one characters, it checks commutation on generators using the
intertwining equivalence of smooth contragredients and the class equivalence
for determinant twists. The two rank-one models intertwine through their
character lines. Commutation with unitary inclusion then gives the rank-one
clause in the full lattice.

For the determinant clause the intertwiner carries each central scalar
action across. The proof pulls the central-character witnesses on the basis
back along the inverse basis bijection. Reindexing the multiplicity-weighted
product preserves the virtual central character, so the same character
still pulls back along the chosen geometric reciprocity map to the Weil
determinant.

For a pair of basis classes, the proof uses the congruence of the JPSS
symmetric L-polynomial and epsilon relations under intertwiners of both
representatives. It pulls back the basis-pair witnesses along the inverse
basis bijection in both variables. Reindexing the finite products preserves
the virtual L-factor and the epsilon scalar, and reindexing the finite sums
preserves the epsilon exponent. The composite uses the same additive
characters, self-dual measures, reciprocity data and local-constant systems.
[Henniart candidate properties](../Global/Factors/HenniartCompositeMapStatement.md)

The construction is derived transport for the Library's unitary model of
Henniart (2000), §3.8(a)–(c), printed p. 451. The paper transports properties
to the candidate on the finite-quotient Weil sublattice and tests twists
trivial on the corresponding norm subgroup. The Library formulates its
predicate for maps of unitary sublattices with the twist and rank-one clauses
over modulus-one characters. The retained source is
`henniart-2000-simple-proof`, SHA-256
`be283c3e8187f1eed365537c72379c3e06e7791756954c2ac783c6beea2979de`.
[Henniart (2000)](https://doi.org/10.1007/s002229900033)
