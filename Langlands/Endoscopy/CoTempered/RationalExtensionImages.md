# Transport on the dual labels of an extension system

Let $L$ be a local group with an index-two identity component and a
rational realization there. Fix a terminal family, center ranks $Z$, a
reindexing of the simple roots and a corresponding extension system $I$.
Suppose the source representation has a finite splitting $S$ with summands
identified, via a group isomorphism $b$, with the models of labels $a_i$.
Let $J$ be an assembled comparison from the pullback of the source to a
representation $X$ with the common center correction of $Z$.

`AssembledComparison.extensionImages` constructs `DualImages` on $X$ with
labels $I.\mathrm{models}.\mathrm{dual}(a_i)$. `Matches.extensionTerms`
provides the character comparison at the degree of each label. Thus
`centerImages` applies without a common degree hypothesis. This use of the
extension system records the full action on the assigned summands, including
the choice between two extensions of the same connected representation.

`extensionImages_mapTotal` identifies the map on the entire sum with
transport through the full comparison. For an operator model built from
$J$, `extensionImages_total` identifies the underlying linear comparison
with the terminal one. Here the model takes an auxiliary additive linear
functor, a target endomorphism and a bijective source endomorphism.
`extensionImages_restrict` applies `restrict_transport` to the pullback of
any full endomorphism. It gives the map through the very same connected
isomorphism $\iota$ as the restriction of `mapTotal`, specifying the lift
in `AssembledComparison.fullEndomorphisms`. Applying `mapTotal_projector`
gives `extensionImages_projector`. All matrix blocks of this lift are given
by `DualImages.mapTotal_block`.

This is a consequence of the terminal comparison for use with the operator
and summand formulations of AGIKMS, Appendix B.3. It makes no claim about
the analytic normalization of either operator.
