# Jacquet multiplicity one after a common unitary twist

`IsKPInducedProduct.isIrreducible_of_jacquetMultiplicityOne_of_unitary_twist`
concerns a realized normalized product on a nonempty block shape.
`IsKPProductJacquetMultiplicityOne` requires that for every comparison cochain
and corresponding metaplectic tensor realization with the fixed central
character, the tensor occur with Jordan–Hölder multiplicity one in the
normalized Jacquet module of its normalized induction along the same block
shape. `HasAdmissibleUnitaryKPBlockRealTwist` requires that a given real
determinant twist make every inducing factor admissible and unitarizable.
Together these conditions imply that the product is irreducible.

Twist the inducing tensor by the common exponent. Unitarity of the metaplectic
tensor product and normalized induction gives an invariant positive form on the
twisted product. Admissibility makes it semisimple. The scalar twist preserves
the lattice of subrepresentations, so the original product has a complemented
subrepresentation lattice. Jacquet multiplicity one supplies an irreducible
socle. A nonzero finite-length representation with those two properties is
irreducible.

The covered criterion follows from
`IsKPInducedProduct.exists_isIrreducibleSocle_of_jacquetMultiplicityOne` and
`admissibleUnitarySemisimplicity`. For the multiplicity-one socle argument
and the underlying reciprocity, see Kaplan, Lapid and Zou, *Classification of
irreducible representations of metaplectic covers of the general linear group
over a non-archimedean local field*, Representation Theory 27 (2023), §5.5,
Lemma 5.8, p. 1071, and §5.2, Proposition 5.2(6), p. 1069.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

Lapid and Mínguez combine Jacquet multiplicity one with unitarity for centered
segments on inner forms in *On parabolic induction on inner forms of the general
linear group over a non-archimedean local field*, Appendix A, Lemma A.4,
manuscript p. 47.
[doi:10.1007/s00029-016-0281-7](https://doi.org/10.1007/s00029-016-0281-7)
