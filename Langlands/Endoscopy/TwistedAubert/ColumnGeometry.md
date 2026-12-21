# Support filtration of the standard column induction

In the geometric lemma calculation of AGIKMS §4.3, pp. 85–86, the middle
representation is a parabolic induction from supercuspidal columns. Here
`Columns.equiv` identifies a chosen model of that representation with
the induction. The support filtration must be on the Jacquet module of
the chosen model, since it already carries the twisted operator.

`Columns.source` is the external tensor product of the actual column
representations. For positive total degree, `glCuspidalTensor` proves
its quasicuspidality. `jacquetIso` applies normalized Jacquet restriction
to the inverse of the chosen identification. For any geometric support
order, `support` transports every step of the support filtration along
this isomorphism. `supportGradedIso` identifies the old graded quotient
with the new one at the very same index. Consequently, `support_vanish`
transfers the vanishing for cells that split a source column.

For a stable cut, `Evaluations` asks for evaluation domains on this
filtration with the prescribed permutation of the cells. It also asks
for the common twisted factors of the induced fixed pieces with whole
columns and the original middle representation. Given such evaluations
for some support order at every stable cut, `flags_of_evaluations`
applies `weylFlag_of_domains` with the vanishing just proved and the
double coset formula for `ColumnOrbits.partner`. `weylData` packages the
result with the coordinate permutation of the given column pairing for
the terminal comparison. The evaluation domains and the common factors
are hypotheses of this construction.
