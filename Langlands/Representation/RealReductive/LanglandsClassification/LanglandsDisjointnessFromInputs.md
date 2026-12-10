# Reduction of Langlands disjointness

`langlandsDisjointnessFromInputs` proves the two implications of
`LanglandsQuotientInjectiveStatement` under the Langlands decomposition,
the basic induction statement, the opposite intertwiner and its coefficient
limit, and the closed-chamber growth bound.

An equivalence of the two irreducible quotients gives a common quotient by
postcomposition with the equivariant linear equivalence. Choose a minimal
parabolic pair and put both data in standard position with respect to it by
compact conjugation. `CompactConjugateLanglandsData` supplies the two
transported inducing data, and `LanglandsQuotientConjugation` transports the
common quotient to both induced modules.
`StandardLanglandsDisjointness` then identifies the two transported data.
The composite of the first transport, this identification, and the inverse
of the second transport gives the desired compact conjugacy.

In the converse direction, `ConjugateLanglandsQuotients` transports both
quotients to one standard module and applies fixed-datum uniqueness. The
passage to a common standard position implements the reduction in Borel and
Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of
Reductive Groups*, second edition, Chapter IV, §§1.1 and 4.9, using the
Library's normalized induction and quotient conventions.
