# Reading an integral full-level test as an affine Springer fibre

Fix a group on the power series disc and evaluate at an algebraically closed
coefficient field. Suppose an abstract group is identified with its loop group
by a multiplicative equivalence, the level corresponds to positive loops, and
the test on cosets is extension of the inverse translate of the Springer
reference section. These are the data of `IntegralLoopChart`.

For a smooth affine disc group, `grassmannianEquiv` descends the loop
equivalence to cosets and applies `fieldCosetComparison`. By the loop criterion
`SpringerDatum.loopCriterion` the assumed extension test cuts out exactly the
Springer fibre, giving `springerEquiv`. The identity coset corresponds to the
trivial framed torsor whenever it is retained.

For a centralizer family with the hypotheses of `functorAction_coset`, take a
centralizer loop whose evaluation is the image of a translating element. Given
two retained cosets related by that translation, choose a representative of
the first. The product of the evaluated loop with its image represents the
second. The formula for `functorAction_coset` thus identifies translation with
the Picard action. No choice of representatives enters the equivalence.
