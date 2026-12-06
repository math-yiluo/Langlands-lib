# The opposite quotient and the standard subrepresentation

`Langlands.KazhdanPatterson.kpOppositeQuotientSubrepresentation` proves
`KPOppositeQuotientSubrepresentationStatement` at universe `u`. For an
irreducible genuine Levi representation \(\tau\), suppose \(\tau\) has
Jordan–Hölder multiplicity one in the standard normalized Jacquet module of
each of its standard and opposite normalized inductions. Then any irreducible
genuine quotient of the opposite induction is isomorphic to any irreducible
genuine subrepresentation of the standard induction.

The proof applies `kpOppositeQuotientSubrepresentation_of_inputs` to
`kpOppositeGenericIntertwiner` and `kpOppositeHeckeSpecialization`. The first
supplies nonzero intertwiners in an unramified family. The second gives a
nonzero map on fixed vectors at the original parameter, commuting with the
compressed group actions. [Generic intertwiners](KPOppositeGenericIntertwinerProof.md)
and [Hecke specialization](KPOppositeHeckeSpecializationProof.md).

The reduction uses this map to find an irreducible subrepresentation of the
standard induction that is also a subquotient of the opposite induction.
Multiplicity one for the opposite induction, applied through exactness of
the Jacquet functor, identifies that constituent with the given quotient.
Socle uniqueness for the standard induction identifies it with the given
subrepresentation. The resulting isomorphism is taken in the genuine
representation category. [Multiplicity-one reduction](KPOppositeMultiplicityOneReduction.md).

The comparison is related to Kaplan, Lapid and Zou, Proposition 5.2(5) and
Lemma 5.8, in *Classification of irreducible representations of metaplectic
covers of the general linear group over a non-archimedean local field*,
Representation Theory 27 (2023), pp. 1069 and 1071. The proof here uses the
two assumed Jacquet multiplicities and the fixed-vector construction of the
common constituent. [Journal article](https://doi.org/10.1090/ert/659).
