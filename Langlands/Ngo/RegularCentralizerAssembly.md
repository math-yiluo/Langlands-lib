# Combined dependencies for the split regular centralizer

`regularCentralizer_results_of_inputs` collects the results for Ngô
§§2.1–2.2 on the split group. It assumes the smooth orbit theorem,
the description of the regular locus including codimension and the
regular semisimple theorem.

These inputs and `toralCentralizer` yield the comparison by
`regularCentralizerComparison_of_inputs`. The orbit and regularity
theorems give the neutralization and its pullback coherence, using
`FppfTorsor.twistedTorsorStatement` for induction. Apply the same
contracted product theorem to the comparison to twist arbitrary
adjoint quotient objects. The three general theorems about maps,
constraints and their coherence supply the laws on each parameter
fibre. `sectionTwistPullback` compares the twist with its restriction
along a map of test schemes. The conjunction retains the generality
of these four theorems for actions with such a comparison.

The geometric regular semisimple orbit theorem also gives equivariance
of the characteristic map for dilation. Combine this with the comparison
and the smooth orbit map to lift dilation uniquely to the regular
centralizer. Commutation with the adjoint action lifts dilation to the
universal stabilizer and preserves the dimension condition on the
regular locus. The weight of the discriminant proves invariance of the
regular semisimple locus.

`regularCentralizer_results` supplies the three inputs with `regularOrbit`,
`lieRegularStatement` and `lieRegularSemisimpleProof`. This gives the
conjunction of the eleven statements without further premises.
