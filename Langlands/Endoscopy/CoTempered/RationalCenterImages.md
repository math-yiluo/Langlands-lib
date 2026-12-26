# The full comparison on operators and on summands

This is a consequence of the rational terminal comparison for the
summands and operators considered in AGIKMS v3, §§6.1, 6.3 and Appendix
B.3–B.5. Let $d=|\Delta|-t$ and let $\chi$ be the correction character
of the ambient split center ranks $Z$. Use a `FullComparison` from the
old representation, pulled back by the group identification $b$, to
$\chi\otimes X$. `OppositeChart.centerMate` gives this target character
for the assigned Levi extension. One can use `FullComparison.changeModels`
to identify the old and new representations with the prescribed models.

`Matches.centerLabel` gives the coefficient equivalence used for an
individual label, with the group and ranks appropriate to that label.
`exactTerminal_of_rank` gives concentration. The remaining inputs are
the rank equality, `InnerTerms`, `StableTerms` and the character
calculation `Computes` of the assigned model. `assigned_label` identifies
the full representation including its component action.

For a given splitting of the old representation, `FullComparison.centerImages`
uses these same character inputs on each label, with assigned rank
$d+Z.\mathrm{total}$. The terminal exactness on each label follows by
retraction from the total comparison. The source identifications match
the old summands to their models, and the label equalities specify their
assigned duals. The construction uses the actual inclusion ranges and
applies the inverse character twist to the entire functor via
`DualImages.ofCommonCharacter`. This requires neither distinct connected
constituents nor preservation of individual supports by an endomorphism.

`center_fullEndomorphisms` gives `AubertModel.FullEndomorphisms` for the
operator model with this comparison, using faithfulness of the rational
Aubert action. This part needs no character computation on individual
labels. `centerImages_total` identifies the total equivalence on vectors
with the terminal comparison for that model. More precisely,
`centerImages_mapTotal` shows that applying the splitting functor to
**any** endomorphism of the old full representation, then conjugating
by the total equivalence, gives exactly `TerminalOperatorModel.transport`
of the pulled-back endomorphism. The inverse twist changes the actions
and preserves the linear maps. `TerminalOperatorModel.restrict_transport`
then identifies their restrictions with transport by the connected
Aubert functor.
