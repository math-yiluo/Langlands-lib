# The discriminant and determinants of invariant forms

`toralFormRows k L ω` places in row $i$ the coefficients of $\omega_i$ in
the basis obtained from the lattice basis $L$ by extension first to $k$
and then to the coefficient algebra. For the ring $S$ of toral functions
and a family of Weyl-invariant one-forms, `ToralFormDiscriminantStatement`
asserts

$$
\prod_{\alpha\in\Phi} d\alpha\ \mid\ \det(\operatorname{rows}_L(\omega))^2
\quad\text{in } S .
$$

Here $d\alpha$ means the linear polynomial `toralLinear k (P.root i)`.
The product includes both signs as in `rootDiscriminant`, following Ngô,
*Le lemme fondamental pour les algèbres de Lie* (2010), §1.10, p. 20.
The hypotheses are a finite reduced based root datum on finite free lattices
and a field satisfying `GoodCharacteristic k b`. Every lattice basis indexed
by `Fin n` is allowed. In the absence of roots the product is one.

The statement is a derived divisibility lemma. Modulo the linear polynomial
of a root, the corresponding reflection acts trivially on polynomial
coefficients. All fixed rows therefore lie in the fixed hyperplane of the
reflection on the character space. Consequently the root divides the
determinant. Combining distinct prime factors up to opposition accounts for
the square. This argument also applies after replacing one gradient row with
any invariant form and is independent of a Jacobian formula.
