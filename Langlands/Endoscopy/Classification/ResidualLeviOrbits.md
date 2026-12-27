# From ordered Levi rows to a common orbital map

`MatrixChart.LeviRows` specifies product formulas at a chosen ambient Levi cut and Weyl term. It is derived from the common orbital descent formula `OrderedCuts.Descent` and the product coordinates for `MatrixChart`. The goal is to apply the *same* GL character to both sides of a matching relation. One cannot assume that the character is a finite linear combination of orbital integrals.

For each lower regular parameter $\delta$, choose a family of GL distributions $O_j$ and a Levi regular parameter for each $j$. The intended $O_j$ are GL orbital integrals. The required properties are as follows.

* The common kernel of the $O_j$ is killed by the inducing character $\Theta$.
* The source Levi orbital value of a supported test is the tensor of $O_j$ and the lower source orbital integral, applied to the normalized constant term in product coordinates.
* The target Levi orbital value on the ordered constant terms is `pairValue` for $O_j$. In the positive constant term expansion the GL test is multiplied by the determinant twist before applying $O_j$. The remaining two tests are evaluated by the lower ordered target, using the common negative key. The sum is divided by the sheet count.

`Detected.functional` factors $\Theta$ through the range of the map $f\mapsto (O_j(f))_j$ by the kernel hypothesis, then extends the resulting linear functional to the full product. The extension is algebraic and its values outside the range need not be canonical.

`Descent.row` turns the common finite sum at each Levi parameter into a linear functional on upper orbital vectors. The target computation first transports the pure tensor to the two packet keys. `LeviRows.row` gathers these functionals for fixed $\delta$ into a vector indexed by $j$ and applies the extension just constructed. On the source, the tensor Fubini identity identifies the result with evaluation after GL contraction. On the target, linearity through the finite sum replaces every $O_j$ evaluation by the inducing character on the twisted test. `pairValue_theta` then recovers the lower target on `PrincipalFactors.send` by bilinearity of the external product.

`LeviRows.orbitMap` assembles all lower coordinates using the ordered geometry at both keys. Its link uses the positive principal trace comparison and principal preimages for the negative tests from `ResidualPrincipal`, with the same universe condition on cosets. The product formulas, detection and ordered descent remain hypotheses. This result constructs the linear map required by `ResidualOrbits` without any finite support assumption on the character as a functional of orbital values.
