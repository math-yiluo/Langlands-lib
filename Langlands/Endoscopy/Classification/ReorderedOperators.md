# Reordering the GL positions

This internal comparison addresses the `Reordered` case in `TerminalLists`. Let $q$ be the source presentation and $p$ the target. An equality of residual keys transports both the residual occurrence set (`entries`) and the space of component representatives (`vectors`). Suppose a bijection $\sigma$ of the GL positions preserves the labels, and choose an equivariant equivalence of the two induced models for each matched residual occurrence. `Reflects` requires the equivalences to intertwine the flip in each position with the flip in its image under $\sigma$.

Treating each equivalence as a splitting with one summand, `resolution` gives a pair of resolutions as in `RefinedResolution`. The indexing uses residual occurrences, so two occurrences with the same label still have distinct positions. `generators` proves transport on the normalizer generators, assuming the action laws for both presentations and `BlockSwaps` on the source.

* The two residual sign actions correspond by transport of the occurrence and representative. The padded representatives have equal ambient classes because corresponding slots have equal block labels, so their generators become equal in the quotient.
* Each permutation acts on the source as the identity by `BlockSwaps.permutation` and is matched with the target unit.
* For a single flip, the component class is trivial on both sides for a bad block. For a good block the classes agree by equality of the inserted labels. The operator comparison is exactly `Reflects`.

The resulting resolution satisfies `OnGenerators` and hence gives a trace lift by `TraceLift.of_generators`. The equivalences and the flip comparison remain operator inputs.
