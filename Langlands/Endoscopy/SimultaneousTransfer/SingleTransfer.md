# Gluing transfers for one datum

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
I.2, pp. 34–35, specify transfer by equalities on strongly ambient-regular
points and state individual existence on p. 35. This module gives a
local-to-global argument for the equalities. The local input is explicit.
It concerns matching one source test on a neighborhood of a single parameter.
It imposes no cuspidality condition and no equations away from that neighborhood.

`LocalMatching.Parameters` consists of a continuous twisted-conjugacy
invariant on the source and a stable parameter downstairs on the target.
For every matching pair the two parameters must agree. Thus the parameter
of a nonzero row belongs to a compact set depending only on the source
test. Indeed, `row_zero` would apply if every matching source evaluation
vanished, and `OrbitParameter.support` bounds the parameters of the nonzero
ones. This argument also covers empty matching loci.

For a zero-dimensional parameter space, `Parameters.existsMatches` applies
`glueEvaluations` to the stable orbital evaluations indexed by the specified
strongly regular rows. The cutoff on auxiliary tests is `StableParameter.cut`.
Its orbital identity preserves the full normalized row on the selected
clopen. The result is one auxiliary test satisfying all the row equations
for the given source test, assuming `Parameters.Germs`.

`ClassChart.parameters` reuses the ambient class parameters for each top
occurrence, on the whole parameter space. The closed locus used in
cuspidal comparison does not constrain this matching problem.
`ClassChart.topExists` obtains the top existence hypothesis from these
local solutions. For proper pairs `lowerExists` allows a separate space and
local solutions for each occurrence. The module does not prove existence
of the matching germs.
