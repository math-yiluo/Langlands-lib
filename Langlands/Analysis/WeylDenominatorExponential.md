# The Weyl denominator as a quadratic eigenfunction

Given a character \(\chi\) of the weight group and an additive family
of complex-valued linear covectors \(\ell_\mu\), evaluate the Weyl
denominator by sending each weight monomial \(e^\mu\) to
\(\chi(\mu)\exp(\ell_\mu(x))\). This evaluation is multiplicative.
`exponentialWeylDenominator_apply` gives its positive-root product.
When twice the shift is the sum of the positive roots, its square is
the product of the factors for both signs of each root, multiplied by
\((-1)\) to the number of positive roots.

The Weyl denominator identity expresses the same function as a finite
sum over the Weyl translates of the shift. If their covectors have
a common inverse quadratic value, the constant-coefficient quadratic
acts on the denominator with that eigenvalue. The proof applies the
linear exponential equation to each summand.
