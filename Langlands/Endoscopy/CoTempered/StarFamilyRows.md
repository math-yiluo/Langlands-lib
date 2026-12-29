# The segment comparison at an arbitrary block

`StarFamilyRowsStatement` is the part of the argument for `StarFamilyHeadsStatement` that does not depend on odd multiplicity or vanishing of a Jacquet power. This makes it applicable also to the segment hypothesis of `InitialDirect.LocalInputs`. It is a derived comparison for AGIKMS §§7.3 and 7.5, pp. 126–132, using the paired segment calculation of Appendix C, Theorem C.4.4(1), pp. 175–176.

Cut a local system $L$ at the standard degree $N$ of $G$ and use its table over the extension of $G$. Assume the component claims below $G$ and `ComponentEarly` there. Use field coordinates at every key and tempered block labels in those coordinates for a given Weil basis embedding. Assume a tower of Jacquet data over a p-adic field, segment attachment and the rank formula in that basis. Fix actual Jacquet operators, an injective coding of good tempered occurrences and such an occurrence $\sigma$.

For a label $\rho$ and a length $d\ge 2$ assume `StarFamilyHeads.Models` at $\sigma,\rho,d$. This includes finite induction and support geometry, the GL rows for both end deletions of the segment, the interior when present, presentations on the family of $\sigma$, the endpoint comparison and the exceptional rank-one addition and model comparison above split rank zero. See [the family geometry](StarFamilyHeads.md) for the detailed conditions.

Then `InitialBounded.Segment` holds on the family spectrum at this block with the given Jacquet operators. No condition on the multiplicity in $\sigma$ is required.
