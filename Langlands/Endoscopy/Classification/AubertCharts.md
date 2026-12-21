# Common parabolic charts for the two Aubert comparisons

The ordered comparison uses a family of cuts on the group acting on each
component. At zero this group is the open identity subgroup. The principal
comparison uses ordinary parabolic charts on that subgroup. The construction
`GLComparison.PrincipalExtension.data` uses the ordered charts at zero as
the ordinary charts in `PrincipalData`. The extension supplies the twisted
cuts, the ambient orbital rows and the rows at each Levi embedding.

## Measures and constant terms

`LocalGroup.Cuts.ordinary` takes the parabolic, Levi, unipotent radical,
semidirect decomposition and Levi Haar measure directly from the component
cut. Both constructions restrict the whole admissible representation to the
identity subgroup. The Jacquet and induction functors then agree by
definition, so the admissibility proofs in `LocalGroup.Cuts` apply.
The cut gives `IsUnimodularModulus`, so conjugation by an element of the
radical preserves its Haar measure. Each cut also supplies second
countability of the acting group.

`ordinaryConstant` takes the same Iwasawa chart and its normalized constant
term with trivial character. The measure on the connected subgroup is the
comap of the full Haar measure by inclusion. The ordered constant term
precomposes this chart operation with restriction of the full test.
`ordinary_constant_term` proves that evaluating the ordinary Jacquet sum on
the restricted test's constant term agrees with evaluating the ordered Levi
distribution on the full test's constant term. Linearity reduces this to
one irreducible label, where the measures, representations and tests agree
by definition.

## Indexing and normalization

Given a relabelling of the ordered rows at zero by `packetRows`,
`OrderedCuts.ambientIndex` inverts the bijection `principalLabels` from
`AubertOriented` on standard labels. The type of `PrincipalData.ordinary`
requires a value for every label. Outside the standard subset the definition
uses the ambient index of the empty flag with false orientation. The proof
of normalization uses only standard labels.

At the label of each ambient index `ambientIndex_label` recovers that index.
Consequently all three subgroup equalities in `SameParabolic` are reflexive.
`PrincipalExtension.normalized` now follows from `normalized_of_packetRows`
given the model duality and the ordered induction identity at zero. This
construction does not assert that the orbital rows present the transfer
relation or that matching descends to the Levi subgroups.
