# Local row relations in charts

For an open partial homeomorphism, `CorrespondingOpens` records opens in its
source and target that map into each other. `ChartSectionEquiv` assigns ring
equivalences to the section rings of two sheaves on these opens, with a
compatibility law for restriction.

`hasLocallyGeneratedRowRelations_of_charts` proves that a sheaf has locally
generated row relations when each point has a chart with such an equivalence
to a sheaf that has locally generated row relations. The result is a locality
property of `HasLocallyGeneratedRowRelations`. It uses the pointwise
expressions for finite linear relations in that definition.

Given a row of sections on an open and a point of the open, the proof
intersects the open with the chart source and transports the restricted row to
the corresponding model open. It takes local relation generators in the
model and transports them back with the inverse ring equivalence. For a
relation on any smaller open, it transports the relation to the model,
expresses it locally as a combination of the generators and transports the
coefficients back. Compatibility with restriction identifies all the
transported equations with the required section equations.
