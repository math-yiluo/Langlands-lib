# The terminal sign from a tempered Arthur row to its Aubert dual

`Langlands.Endoscopy.CoTempered.mixedTemperedSign` proves
[`MixedTemperedSignStatement`](MixedTemperedSignStatement.md), the
tempered-to-swapped direction of AGIKMS, Proposition 4.1.3. For any two
rows as in the statement, the scalar comparing the terminal action of
the twisted Aubert complex with the target Arthur action is
`MixedCross.sign r.lift Y`. This is $(-1)$ raised to the number of pairs
of infinitesimal Weil constituents under the duality specified by `r.lift`.

The proof applies
[`mixedTemperedSign_of_columnWeyl`](MixedTemperedSignReduction.md).
For each row context, that reduction takes the supercuspidal part of
the full correspondence and uses `matched_weilDual` to match dual Weil
classes with cuspidal columns under the pinned twist. This identifies
the pairs counted on the Weil side with the pairs used in the column
calculation, both for ordinary duality and for conjugate duality.

The geometric input is
[`TwistedAubert.columnWeyl`](../TwistedAubert/ColumnWeylProof.md).
It supplies Weyl data for the Whittaker-normalized ordered cuspidal
induction, allowing pairwise distinct fixed middle columns. Lean uses
this theorem at universes `u,l,u`, as required by the reduction.
The row comparison therefore holds for every `RowContext` at universes
`u,t,l` with no additional Weyl data as a hypothesis.
