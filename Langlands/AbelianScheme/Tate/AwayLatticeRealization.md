# Realizing a prime-to-\(p\) Tate lattice

`exists_primeToPLattice_realization` realizes an additive subgroup of the
rational prime-to-\(p\) Tate module by an abelian scheme with an isomorphism in
the \(\mathbb Z_{(p)}\)-linear isogeny category. The base is connected and locally
noetherian with invertible prime-to-\(p\) indices. The theorem takes a point over
an algebraically closed field, finiteness of the fibres of all finite étale
covers at that point, and `TorsionFiniteEtaleStatement` for the torsion levels.
It assumes that every finite subset of a single fibre of \(A \to S\) is
contained in an affine open of the total space \(A\). The subgroup is monodromy
invariant at the chosen point and lies between the two rescalings of the
integral Tate image by one prime-to-\(p\) index \(n\).

The construction implements the lattice normalization by an isogeny in Lan's
thesis (2008), Proposition 1.4.3.3, using the quotient construction in
`CommensurableInvariantLatticeRealizationProof`. Take the integral preimage of
\(nL\) and its image in the \(n^2\)-torsion. Evaluation has kernel the
\(n^2\)-multiples in the prime-to-\(p\) tower, which the lower bound puts in that
preimage. The torsion subgroup is monodromy invariant, so
`invariantSubgroupRealization` gives a finite étale subgroup scheme. Form its
quotient and factor multiplication by \(n^2\) through the quotient arrow.
`integral_exists_map_reverse_iff` identifies the image of the reverse arrow on
the integral tower with the preimage of \(nL\). The upper bound ensures that
every element of \(nL\) has an integral preimage. Dividing the quotient arrow
and its reverse by \(n\) gives the isomorphism and maps the integral Tate group
of the quotient onto \(L\).
