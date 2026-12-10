# Complex simple inversion on compact-finite flat values

Fix two adjacent blocks of \(\operatorname{GL}_1(\mathbb C)\), a positive
integer \(n\), and the standard additive character. The simple
Gamma-normalized integral of a compact-finite flat input is continued
to the source half-plane. At a parameter regular for both meromorphic
presentations, its value is a compact-finite vector for the permuted
blocks. When both source half-planes contain the respective parameters,
the opposite continuation applied to that vector gives \(n^2\) times
the input.

The proof uses `kpComplexAdjacentContinuation` to evaluate each
continuation as \(n/\alpha\) times the corresponding normalized
presentation. The two values of \(\alpha\) are
\((-1)^{k_i}\mathrm i^{|k_i-k_j|}\) and
\((-1)^{k_j}\mathrm i^{|k_i-k_j|}\). Their product is one by the
parity of \(k_i+k_j+|k_i-k_j|\). The reverse input is transported back
to parameter zero in the compact picture. The compact transport
composition returns that input at the permuted parameter.
`complexSingletonNormalizedCocycle` gives the cleared product of the
presentations. After dividing by their regular denominators,
`normalizedValue_one` identifies the product with the identity.
