# Simultaneous evaluations from local families

Take a nonstandard Levi pair and two label fields over the same finite
residue field with the same quotient action. For each side take an induced
diagram with real frames and two systems of `LocalData` on it, one per field.
For residue characteristic above `pairedPrimeBound`, `RealizedTransferStatement`
gives a `PairedLieEvaluation` over each field. `LocalData.Evaluates` ties each
tower to the given diagram and its ordinary families. Each displayed value
uses the reduction normalization of the centralizer, obtained from the
ordinary data with their standard compact measures. The regular parameter
maps satisfy `PairedMatching`, including coverage in both directions and
preservation of their graphs.

Assume the weighted facet independence statements in the two sets of
universes, the ordinary kernel statements over both fields, and toral
integrality over both fields. Then for every pair of matching regular
parameters the two reduction-normalized stable values agree separately
across the fields. This includes nonintegral parameters. For any corresponding
measures within each field, `PairedLieEvaluation.CommonScale` says that the
second pair of values is the first multiplied by a single positive real
number. This number may depend on the matched parameters and measures.
The integral identity on either field implies the full regular identity on
the other, and the regular identities are equivalent.

This is a consequence of the local realizations, simultaneous parameter
matching and regular Lie comparison. In particular the reduction values
are themselves matched by `RegularLieNormalizationStatement`. Replacing
corresponding measures rescales them together. The statement keeps the
individual geometric comparison hypotheses explicit and assumes the local
families over both fields.
