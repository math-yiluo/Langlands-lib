# Disjointness in standard position

`StandardLanglandsDisjointnessStatement` compares two Langlands data in
standard position relative to the same minimal pair. For an inner-type group,
a common irreducible quotient identifies the data via conjugation by the
identity in the maximal compact subgroup, given basic induction, scalar
opposite intertwining and its coefficient limit, and the closed-chamber
growth bound.

This is the standard-position conclusion of Borel–Wallach, *Continuous
Cohomology, Discrete Subgroups, and Representations of Reductive Groups*,
second edition (2000), IV.4.9, pp. 86–87. The parameter and coefficient
comparison identifies the parabolic subgroups, split components, complex
parameters, and zero Levi subgroups, and gives a common nonzero inducing
coefficient. The inducing representations are irreducible and unitary by
the inducing-representation hypothesis of Langlands data. Identifying their domain groups
by the subgroup equality, `unitaryRepresentationsCommonCoefficient` gives
the equivariant linear isometry, whose continuous linear equivalence
provides the inducing equivalence in `IsKConjugateLanglandsData`.
