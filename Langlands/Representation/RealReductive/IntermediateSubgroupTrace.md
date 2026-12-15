# Finite-index character sums on a smaller normal subgroup

Let $H≤U≤G$ be normal subgroups of a topological group with $G/U$ finite.
For a section $r$ of $G/U$ and a function $Θ$ on $H$,
`intermediateSubgroupCharacterSum` evaluates at $h∈H$ to
$$\sum_{q∈G/U} Θ(r(q)^{-1}h r(q)).$$
The definition allows any family of representatives indexed by the quotient.
In the trace formula the section property is required.

`integral_intermediateSubgroupCharacterSum` considers a representation of
$U$ on a complex Hilbert space and its restriction to $H$. The measure on $G$
is bi-invariant and $H$ is measurable, with measure pulled back from $G$.
Take a test $f$ vanishing off $H$ whose integrated action on the induced space
is trace class. Assume that each conjugated test on $H$ gives an integrable
pairing with $Θ$ and that this pairing computes the trace of its integrated
action. Then pairing $f$ with the displayed sum on $H$ is integrable and gives
the induced trace.

The proof adapts `integral_normalSubgroupCharacterSum_eq_traceSum` to two
different subgroups. The corrected identity-coordinate inclusion intertwines
on $U$, hence also on $H$. For each $q$, `conjugateCompressionAlong_integral`
identifies the compressed operator with the integrated conjugated test on $H$.
The change of variables by conjugation preserves the measure on $H$ and moves
the conjugation to the density. Summing and applying
`conjugateCompressionTraceSum_finiteIndexInducedAction` recovers the trace
with multiplicity one.
