# Signed extensions for Arthur rows

The two extensions in `MixedSignedStatement` occur in the argument for
AGIKMS, Proposition 4.5.2 and Corollary 4.5.3 (arXiv:2410.13504v3,
pp. 94–96). The theorem `Langlands.Endoscopy.CoTempered.mixedSigned`
proves both assertions for the prescribed general linear group models.

Apply `MixedOperators.RowContext.mixedSigned`. The terminal Aubert
comparison for induced products comes from `terminalProduct`. The theorem
`arthurRow` supplies the swap of Arthur rows. For the tempered comparison
in `RowContext.diagonal`, `TwistedAubert.columnWeyl` gives Weyl data for
the Whittaker-normalized action on the ordered cuspidal induction.
`mixedTemperedSign_of_columnWeyl` matches the paired cuspidal columns to
the Weil constituents that determine the sign. The Artin labels in
`RowContext.labels` identify the Langlands heads of the given rows and
the segments of the chosen block.

For a singleton, the labels identify both heads with those for the isolated
segment. `SegmentRow.singleModels` makes the comparisons for the given
rows, and `SegmentRow.signedSingle` supplies the signed extension. For a
family, deleting the distinguished index by `Fin.succAbove` yields the
residual row. The centered residual label and the label of the isolated
diagonal row identify the factors used by `SegmentRow.signedFamily`.

In this second case `SegmentRow.comparisons` uses `InputSequence.embedding`
on the isolated segment sequence. It transports the terminal map of its
inclusion through the ordinary dual identifications. Exactness at the first
term gives injectivity of the resulting map $j_0$ from `low.rep` into
the opposite half twists of the prescribed base. `RowModels.family`
induces $j_0$ with the residual factor `hat.rep` first. With $\iota$ the
identification of the given submodule with the untwisted pair, the
inclusion satisfies `ext.j x = pairMap ha hb h hat.rep j₀ (ι x)`.

In both cases the `sub` and `quot` identities of `MixedOperators.Signed`
compare the middle operator with the supplied row actions. On the
submodule it induces `MixedCross.sign lift X` times `sub.action`, and
on the quotient it induces the supplied scalar $\beta$ times `tgt.action`.
