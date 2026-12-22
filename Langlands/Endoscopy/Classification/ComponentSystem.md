# Local induction with the torus criterion for the orthogonal plane

This is a specialization of the standard-degree induction in [Induction](Induction.md)
to the local tables of [LocalSystem](LocalSystem.md). The packet conditions are
those of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3,
§§1.5–1.6 and 1.10 and Hypothesis 5.1.1, with the binary orthogonal group
as in §1.2 and Example 4.4.1.

`LocalSystem.componentClaims` changes one field of `LocalSystem.claims`.
It tests each label by [ComponentTempered](LocalPacketTemperedness.md).
When the specified identity component is abelian of index two, this asks for
unitarizability. In all other cases `componentMembers_iff_of_not_abelianIndexTwo`
identifies the condition with `TemperedMembers`. No packet, character,
intertwining operator, comparison or parameter changes. In particular the
criterion on **parameters** is still `Index.Tempered`. All inductive uses of
`Below` in `ComponentEarly` use the changed claims, including at smaller degrees.

`ComponentTemperedSubset` imposes the criterion on the support and asks that
the map from occurrences to support be bijective and that the pairing descend.
In `componentSubset_iff`, injectivity of labels and surjectivity onto their image
supply an inverse to that map. Composing the pairing with the inverse gives the
required character assignment. Conversely bijectivity gives multiplicity one,
and the criterion on the image applies to every occurrence.

`componentHypothesis511_iff` converts the tempered stage of the character
relations through the given degree into this subset formulation.
`componentHypothesis1104_iff` identifies the other packet input directly.
`componentBoundary` obtains the two inputs and the packet relations on all
residual Levi indices from the smaller conclusions and `ComponentEarly`.
At equal degree only the restricted comparison and tempered step are needed,
including for a different family of the same degree. Strict descent of
residual indices follows from `standardDescent`.

`componentConclusion` applies `stagedInduction` to the new claims. This last
implication assumes all nine steps. It does not construct the comparisons or
deduce statements using the full-center test on split $\mathrm O_2$.
