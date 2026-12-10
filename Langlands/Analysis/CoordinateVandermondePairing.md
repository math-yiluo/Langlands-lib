# Differential pairing of block Vandermonde polynomials

Partition a finite coordinate set into ordered blocks of sizes \(r_i\).
`coordinateBlockVandermonde` is the product of \(X_a-X_b\) over
ordered pairs \(a<b\) in each block. Its differential self-pairing at
zero is
\[
\prod_i\left(r_i!\prod_{j=0}^{r_i-1} j!\right).
\]

The proof uses the Vandermonde determinant on the negative coordinate
variables. The determinant expansion has one term per tuple of block
permutations. The exponent assignment determines the permutation in
each block, and all assignments have the same product of factorials.
The monomial pairing therefore retains only equal assignments, whose
coefficients square to one. Counting the tuples gives the factors
\(r_i!\).
