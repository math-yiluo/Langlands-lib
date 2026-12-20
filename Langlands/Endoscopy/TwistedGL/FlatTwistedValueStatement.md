# The twisted operator on a complex parameter line

`FlatTwistedValueStatement` gives the compact model part of the
continuation on pp. 70–71 of AGIKMS. It concerns the upper arrow of
Theorem 3.4.2 and uses the direction from the pinned parabolic to the
standard one. The parameter $s$ is real and weakly decreasing, as in the
second ordering of the strings in §3.3.

Suppose the blocks are tempered irreducible admissible representations.
Let $U$ be a twisted value at $s$ in the sense of `IsTwistedValue`. Its
three factors are the pinned pullback, the normalized intertwining value
with target identified by equality, and the induction of fixed block
equivalences. There exists a twisted value $W$ at zero whose transport
`flatOperator W s` is $U$. At **every** complex multiple $zs$, the same
transport of $W$ is a twisted value for the same permutation, block maps,
character and measure and satisfies the twist covariance equation on all
sections.

This derived statement uses the equality of the permuted pinned parameter
with $s$ implicit in the target of the intertwining map. Both lists before
and after permutation are decreasing, so only equal entries are inverted.
Their equality persists along the line, the situation of
`EqualInversionShiftStatement`. The pinned pullback preserves compact
restriction because the pinned involution preserves the maximal compact
subgroup. The induced block maps act on section values independently of
the parameter. These observations explain the compact model formulation.
No normalization of the block equivalences by a functional is imposed here.
