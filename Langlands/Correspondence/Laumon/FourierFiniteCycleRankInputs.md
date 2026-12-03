# The inputs to the finite-target Fourier rank formulas

`FourierFiniteCycleRankInputsStatement` gives the implication from
`FourierFiniteVanishingCyclesStatement` and `FourierLocalRankStatement`
to `FourierFiniteCycleRankStatement`. It applies to the ranks in
Laumon (1987), (2.3.2) and Corollaire (2.3.2.3), pp. 159–160.

The proof applies `fourierFiniteCycleRankReduction` with the special
and nearby stalk comparisons proved by `finiteTargetSpecialStalk`
and `finiteTargetNearbyStalk`. These identify the cohomology ranks of
the first two vertices of specialization with the closed and generic
stalk dimensions and supply their finiteness. Euler additivity and
degree concentration yield the signed rank difference, and the
vanishing-stalk isomorphism transports the finite rank to the chart
stalk. The local rank formulas give the two evaluations of the
difference for nonzero coordinate and for the origin.
