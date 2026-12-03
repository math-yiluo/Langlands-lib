# Descent along a finite unramified Galois extension

`unramifiedFiniteBuildingDescent` proves
`UnramifiedFiniteBuildingDescentStatement`, the case of ramification index
one of Kaletha and Prasad,
*Bruhat–Tits Theory: A New Approach* (Cambridge University Press, 2023),
Theorem 12.9.2, printed pp. 463–464. The construction uses Axiom 4.1.27
and §9.2.1, with the authors' *Corrections and additions* of
1 November 2024, PDF p. 39. The exact hypotheses and conclusion are in
[BuildingDescent](BuildingDescent.md).

Embed the finite field in a separable closure of the base. The ramification
index and finite residue field place its image in the inertia fixed field.
Comparing inertia inside this closure identifies the two maximal unramified
fields over the finite field, with agreement of their normalized valuations.
The induced group-scheme comparison identifies the two upper buildings by
an isomorphism equivariant for the automorphisms over the finite field.

The two unramified descent embeddings identify their sources with the
fixed loci of the corresponding coefficient actions. Factoring the base
embedding through the finite-field fixed locus gives the descent map and
its rational-point equivariance. The finite semilinear action agrees with
restriction of the upper action by comparison on vertices and segments.
The proof uses `galoisBuildingAction` to obtain the finite action and
`galoisBuildingActionUniqueness` to identify it with the supplied action.
Surjectivity of restriction on the field automorphism groups gives the
fixed-image equality.

The units of the extended base split torus fix the upper image of a point
of the base apartment. The singleton model at the corresponding
finite-field point gives a finite-field apartment through it with a torus
containing the extended base torus. This uses the model comparison in UR 4
and integral conjugacy of split tori as in Proposition 9.3.11(1).
Agreement on cocharacter translations and on segments gives the affine
map and its prescribed linear part. Rational-point equivariance gives the
formulas on the translated apartments.

The invariant upper metric restricts to the finite-field fixed locus.
Agreement of the actions and surjectivity of restriction make that metric
invariant for the finite Galois action. Any such finite-field metric
realization then induces a metric realization on the base building by
restriction to the finite fixed locus, with the stated distance equality.
