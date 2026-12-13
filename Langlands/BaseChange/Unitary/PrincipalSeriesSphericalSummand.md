# The spherical summand of a unitary principal series

For the spherical constituent in the two closed chambers see J.-P. Labesse,
*Fonctions élémentaires et lemme fondamental pour le changement de base
stable*, Duke Math. J. 61 (1990), §4, Proposition 6, pp. 523–524.
`BorelData.sphericalSummand_of_unitary` treats inducing characters of
absolute value one. It gives both an embedding and a quotient map for
every spherical constituent under the stated Iwasawa, topology and
modular character hypotheses.

`HasSphericalSummand K A` records that the translates of the fixed vectors
span an irreducible representation and that the inclusion of that span has
an equivariant retraction. This formulation isolates two consequences of
semisimplicity when the fixed space is a line. By `PrincipalSeriesFixedLine`
there is an irreducible spherical subquotient. The embedding supplied by
`CuspidalSupport.constituent_of_semisimple` takes its fixed line onto the
ambient fixed line. Its entire image is the desired span since the orbit
of any nonzero vector generates the irreducible representation. Extending
the identity of the span across the inclusion as a group algebra module
map gives the retraction.

For the principal series, the compact quotient and continuous projection
give admissibility. The torus is commutative and the radical is a limit
of compact subgroups, so both are unimodular. The semidirect product
formula identifies the modular character of the Borel with the action
modulus on the radical. The usual inner product on the character line is
invariant. The compact quotient theorem in `NormalizedInductionUnitarity`
therefore gives an invariant positive form on normalized induction.
`admissibleUnitarySemisimplicity` now applies, and the same semisimple
constituent theorem gives the two maps. This argument allows reducible
unitary principal series.
