# Transport of the tame finite-place integral splitting

The uniqueness of the integral special linear section is a group-theoretic
step in the normalization of the finite-place cover in Kazhdan and Patterson,
*Metaplectic forms*, Proposition 0.1.3. Over a local subring in which the degree
is a unit, divide the parameter of an elementary transvection by that degree.
Any two lifts of this divided transvection have the same power at the degree,
because their quotient is central and killed by the degree. Hence two
homomorphic sections agree on every integral transvection.

The proof uses elementary elimination over the local ring to factor an
integral matrix as a product of transvections times a diagonal matrix. In
determinant one, the diagonal matrix is a product of simple coroot matrices
whose parameters are partial products of the diagonal units. Each coroot is
itself a product of two integral root Weyl words, and each Weyl word consists
of three transvections.

For general linear matrices, the same uniqueness argument applies on
determinant one. It gives equality on the whole integral subgroup once the two
sections agree on integral diagonal matrices. To check that agreement, the
finite-place cover equivalence takes the adelic coordinate section to the
coefficient of the supplied special-linear section at the determinant
embedding, expressed in the Steinberg pushout. This section agrees with the
tame integral special-linear section by uniqueness. On a diagonal matrix the
determinant embedding is monomial, where the tame section agrees with the
Bruhat section.

`exists_kpFinitePlaceNormalizedIntegralSplitData` applies this comparison at a
tame finite place of a number field in matrix size at least two. The valuation
ring agrees with the finite-place integral ring of the adelic construction,
and tameness makes the degree a unit there. The result uses the specified
special-linear splittings and the inverse-symbol values of the Steinberg
kernel characters on torus defects. It yields normalized local split data
whose lift on the integral subgroup is the image of the adelic coordinate
section. The comparison supplies the integral level used in the spherical
calculation of Proposition I.2.4.

`kpFinitePlaceNormalizedIntegralSplitData` chooses these split data at each
tame finite place. Its specification records normalization and the equality
of lifts on the integral subgroup.
