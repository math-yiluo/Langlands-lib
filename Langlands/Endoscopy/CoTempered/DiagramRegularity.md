# Regularity of the composites at the marked parameter

In AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, Theorem 6.5.1, Steps 2–4,
pp. 115–117, five of the six arrows in the rectangle are regular at
zero. The maximal operator has a separate regularity input. The dotted
arrow may have a pole. `DiagramRegularityStatement` states a criterion
for passing from these individual regularity inputs to `Charts.Regular`.

`Charts.Holomorphic` tests a single arrow on constant sections against
all algebraic linear functionals in the given trivializations.
`Intermediate.RegularArrows` imposes this on the two reorderings,
the two long operators, the sorted operator and the maximal operator.
The additional charts in `Intermediate` make the two image inclusions
constant. Since each inclusion is injective, a functional on its source
can be extended across the inclusion. This allows the long operators to
control coefficients of the quotient maps.

For compositions one needs to handle varying sections in the intermediate
spaces. The relevant charts respect one open subgroup $K$. A smooth input
is fixed by an open subgroup of $K$, and the intertwining maps preserve
these fixed vectors. `Fiber.AdmissibleSteps` requires admissibility at
zero of the two inductions at $P_1$, the translated sorted induction and
the original maximal induction. Thus the intermediate fixed-vector spaces
are finite dimensional. Expanding in bases reduces the coefficients of
the composites to finite sums of products of scalar functions.

The conclusion concerns the two paths into the translated maximal
induction and the maximal operator followed by the right image inclusion.
This module states the implication. It presupposes the indicated charts,
admissibility and individual regularity results.
