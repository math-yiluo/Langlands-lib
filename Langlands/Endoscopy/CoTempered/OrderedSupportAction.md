# Conjugate pairs of maps on the restricted induction

`OrderedSupportActionStatement` concerns a group \(G\) with an index-two
subgroup \(H\) and a chosen outside involution \(\epsilon\). Use a rational
realization on \(H\) and matching signed terminal data for \(G\). If two
maps of restrictions \(f,k:X|_H\to Y|_H\) satisfy
\[
k X(\epsilon)=Y(\epsilon) f,
\]
their images under the rational Aubert functor, expressed on the
restrictions of the two assembled objects, satisfy the same equation for
the assembled actions. `OrderedSupportAction.lift` uses the restriction
isomorphism from `RationalAssembledIso` at each end. Neither map needs to be
a morphism for the full group.

This is an internal extension of `IndexTwo.TerminalData.map_component`
to the rank decomposition in `RationalRankDecomposition`. Maps on
restrictions preserve the rank summands by `rank_hom_zero`. On each
summand the signed terminal comparison is natural for maps of the given
rank. This gives the conjugation identity after assembly. In the
two-support case of AGIKMS Proposition B.3.2, the maps of interest are
the two complementary projections onto the supports of an induction.
