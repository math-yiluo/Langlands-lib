# Comparing weights on two inducing representations

Take blocks at a common level $N$ for $\sigma$ and $\tau$, with an inclusion
$f$ of $\sigma_t$ in $\tau$ split by an equivariant map. On the base chart
let $i$ represent `sectionUp` on the fixed spaces. On each other chart the
compact subgroup is the same, so `transfer_up` gives the corresponding $j$.

For $s+t$ in the first regular set and $s$ in the second, these conditions
persist after adding a sufficiently small chamber shift, and also after
adding half that shift. Apply `StandardIntegral.compare_split` in the two
directions between the charts. Each direction contributes a nonzero scalar
independent of the shift. Commuting addition of $t$ with addition of the
shift aligns the parameters. The comparisons at zero, the full shift and
the half shift now give equality through $i$ of the chamber operators by
`WeightBlock.compare_chamber`, where the scalars cancel.

`WeightBlock.compare_weight` passes from these local identities to the
limits of the finite weighted sums. The preimage of the first regular set
under $s\mapsto s+t$ is dense by openness of translation. Its intersection
with the second dense open set is dense. Both weights are continuous, so
`IsWeightBlock.split` gives $iW_\sigma(s+t)=W_\tau(s)i$ on the blocks for
all $s$.

To deduce `splitWeightNaturality`, choose the compact picture of $\sigma$.
Smoothness at zero supplies an open stabilizer of the input section in those
coordinates. Intersect it with the compact subgroup and use block existence
for both representations at that level. The input belongs to the first
block by the induced action formula. Its image under $i$ represents the
specified second section by equality on the compact subgroup. Apply the
block identity at $s=0$ and the two defining equations of `IsWeight`.
