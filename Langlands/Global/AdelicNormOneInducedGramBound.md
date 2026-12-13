# The norm-one restriction and the induced Gram form

For a standard parabolic with Levi $M$, `normOneInducedRestriction` evaluates an
inducing function at $mk$, with $k$ in the compact subgroup and $m$ the chosen
representative on the norm-one Levi quotient. The measure is the product of
probability Haar measure on the compact subgroup and the quotient Haar measure.

`memLp_normOneInducedRestriction` shows that a square-integrable inducing form
restricts to an $L^2$ function. Continuity descends from the group by invariance
under the rational Levi. The norm-one Levi criterion
`isSquareIntegrableInducedForm_iff_normOneLeviSquare` then gives integrability of
the squared norm.

`exists_normOneInducedRestriction_pairing_bound` bounds the integral of a linear
combination of a finite family of these restrictions against the conjugate of
a fixed test with $L^2$ restriction. The bound is uniform over all coefficients
for which the induced Gram form has a prescribed value $s$. This is the form
of the estimate suited to an intertwining isometry.

The proof uses `exists_inducedInnerProduct_eq_mul_normOneInducedInnerProduct`
to identify the entries of the induced Gram matrix with a common positive
multiple $C$ of the restricted pairings. Products of the $L^2$ restrictions
are integrable, so Fubini gives the product-measure formulation. The abstract
lemma `exists_integral_norm_le_of_fixed_gram` passes to $L^2$ classes and
expands the inner product of the linear combination with itself. Its squared
norm is $|s|/C$. The class of the sum agrees almost everywhere with the pointwise
sum, so Cauchy–Schwarz bounds the integral by the norm of the restricted test
times $\sqrt{|s|/C}$.
