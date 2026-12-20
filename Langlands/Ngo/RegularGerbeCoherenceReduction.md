# Coherence for the Kostant section

`regularGerbeCoherence_of_inputs` uses `LieRegularStatement` for invariance
of the regular open and `RegularOrbitStatement` to lift the Kostant
section and its orbit to that open. The orbit lift is smooth and
surjective. The adjoint invariance of the characteristic map and the
section identity provide the remaining hypotheses of
`sectionGerbeCoherence_of_twist`. This last theorem uses
`TwistedTorsorStatement` to construct induction with its coherent
restriction comparisons. The group over the section in this construction
is the regular centralizer by definition.

`regularGerbeCoherence` obtains the full statement by applying `regularGerbeCoherence_of_inputs`
with `regularOrbit`, `lieRegularStatement`, `FppfTorsor.twistedTorsorStatement`.
