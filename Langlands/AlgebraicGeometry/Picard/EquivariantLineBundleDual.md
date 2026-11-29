# Duals of equivariant line bundles

`EquivariantLineBundle.dual` gives the internal dual of an equivariant line
bundle with the induced transport on all related pairs. For a related pair,
compare pullback of the dual with dual of the pullback at both endpoints
and dualize the given transport between them.

Dualizing isomorphisms in the same direction preserves identities and
composition. The two middle comparisons cancel for a composable pair.
For precomposition, the composition identity for the dual-pullback
comparison rewrites the comparisons at the two endpoints. Naturality
then moves the dual of the given transport through these comparisons,
leaving the required map of the dual line bundle.

The construction uses the actual coherent isomorphisms in
`LineBundleDualPullback`. It is the relation version of the corresponding
coherent dual construction in `PresheafLineBundleDual`.
