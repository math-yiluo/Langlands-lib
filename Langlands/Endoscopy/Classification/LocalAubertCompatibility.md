# Compatibility of the negative factor with the common duality

The co-tempered comparison of AGIKMS Theorem 5.4.1 is applied to the
negative side of the ordered endoscopic data in §7.6. To use this
comparison inside a single table one needs to identify the groups of the
two factors and keep track of the maps on irreducible representations.

`Duality.Agrees J T` records equality of the target and source groups,
pointwise heterogeneous equality of the equivalence of `T` with the
duality `J` on the source group, and equality of the two sign functions.

`Side.mixedFactor_agrees` eliminates the identifications of the chosen
factor parameters with the parameters at their keys. After identifying
the source key with the original key of the swap, the equivalence is a
cast on labels followed by the duality on the target, and the sign is
the target sign evaluated on that cast. Equality induction on the
identification of the groups gives both comparisons on the source.
`Transfers.Negative.agrees` specializes this argument to the negative
factors at the two representatives.
