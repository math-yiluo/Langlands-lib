# Comparing virtual changes by their quotient

For the fixed field $T$ of the involution of $K[\gamma]$, `normUnit` takes
the field norm from $T$ to the rationals of a virtual change. The change
`ratio` is division in the unit group of $T$, transported back to the
commutant. Its product with the denominator recovers the numerator in
the ambient algebra.

`evenAt_normUnit` restates the test with scalar one as a tensor norm
condition on the rational unit. If the ratio passes this test, so does the
numerator exactly when the denominator does. Multiply a witness by the
witness for the ratio in one direction and by its inverse in the other.

For a regular similitude in a division algebra, `finiteParity_of_gram`
uses this comparison away from $p$. Suppose that the quotient of each
away change by one rational change $b$ is locally of the form $g^*g$.
The transfer to the auxiliary quadratic field proves the test on each
quotient. Assume also that the test at $p$ on the prescribed change passes
exactly when the tests on $b$ at $p$ and infinity agree. Applying the
quadratic product formula to `normUnit` of $b$ now gives finite parity.
