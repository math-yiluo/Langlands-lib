# A comparison with a character twist of the target

Suppose the full signed terminal functor in one rank sends $A$ to a
representation identified by `FullComparison` with $\chi\otimes X$,
where $\chi$ has open kernel and is trivial on the identity component.
This situation arises for an exterior orientation character in opposite
induction. The following construction is internal to the operator and
summand models for AGIKMS Appendix B.

`FullComparison.untwisted` uses that same linear isomorphism as the total
map of a `TerminalOperatorModel` for $X$. The two restricted actions agree
pointwise, so the target still has finite length on restriction. Only the
source identification enters the naturality condition. Hence the original
naturality proof works for every full intertwiner between two sources at
the same rank with the same character. With faithful connected Aubert
action, the auxiliary functor and the prescribed operators, including
bijectivity on the source, `untwistedModel_fullEndomorphisms` gives
`FullEndomorphisms` on this model. No self-twist of $X$ is assumed.

For the prescribed old summands, `untwistedImages` requires the labels to
be the assigned dual labels and uses `Assignment` with this very $\chi$ on
every summand. This retains the outside character test for irreducible
stable restrictions. The `part` equivalences and the total map thus have
the same twist. `DualImages.ofCommonCharacter` cancels it on maps into
$X$. `untwistedImages_total` identifies the resulting total map pointwise
with the one in `untwistedTerminal`.
