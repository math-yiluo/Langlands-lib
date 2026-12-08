# Symmetrized polynomial words

`symmetrizedPolynomialWords` sends a real polynomial in finitely many
variables to a complex linear combination of words in those variables.
For a monomial, the list repeats each index according to its exponent.
The map uses the average of the words obtained by permuting the slots,
with repetitions counted. It multiplies this average by the monomial
coefficient and sums over the support of the polynomial. Every word in
the lift of a homogeneous polynomial of degree \(d\) has length \(d\).

`wordSymbolEvaluation` replaces each letter by a prescribed real
scalar, viewed in \(\mathbb C\). Every permutation of a word evaluates
to the same scalar product. Consequently, evaluation after the word
lift gives the ordinary polynomial value.

`lift_symmetrizedPolynomialWords` evaluates the same words at Lie
generators in a complex universal enveloping algebra. The normalized
permutation formula `symmetricAlgebraSymmetrize_prod` then identifies
their sum with the symmetrization of the corresponding symmetric-algebra
element. The proof uses `Kostant.expand` to encode the exponents and its
commutative product identity to reduce both evaluations to individual
monomials.
