# Proof of simultaneous transfer

`pairedTransfer` uses `pairedMatching` at the common residue cardinality.
It supplies good primes and units in both fields and identifies matches
on the first side with matches after applying the two parameter maps.
In particular $b$ is integral exactly when $j_X b$ is integral, then
exactly when $j_Y c$ is integral, and hence exactly when $c$ is integral.

For each pair of towers over one field, take the Levi Weyl element from
`MatchedValues`. Compatibility of the two torus charts permits
`pairedReductionHaar`, and the Weyl change of chart leaves the reduction
mass unchanged. The Weyl order test from `pairedPrimeBound_conditions`
permits `regularLieComparison` across the two fields. Its mass equality
for the first datum completes the comparison of the four masses.

On an integral match the two ordinary comparisons give equality of
reduction values for each datum by `regularLieComparison`. The second
application uses preservation of the graph of $j$. Write $a,d>0$ for the
measure multipliers supplied by `regularLieNormalization` in the source
and destination. In the source both values are the reduction values
times $a^{-1}$, and in the destination both are the same reduction values
times $d^{-1}$. The common multiplier $a/d$ therefore takes both source
values to their destination values. Cancelling it gives the pointwise
equivalence of the equations, with no division by an orbital integral.
The two coverage assertions of `pairedMatching` then give both directions
of the integral identity.

Finally `regular_of_integral` uses support in a single field. Off the
integral locus the two reduction values vanish by `Supported.zero`, so
their rescalings vanish too. This gives the full equation in that field
and proves the last equivalence when both fields have support.

`pairedTransfer` declares its universe parameters explicitly, in the order
in which `PairedTransferStatement` lists them, and fixes the universes of
the based data and evaluations in its binders accordingly.
