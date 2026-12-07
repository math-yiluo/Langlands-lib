# The logarithm of \(g^\dagger g\)

The module `Langlands.Representation.RealReductive.CartanPolar` constructs
`RealReductiveGroup.logGram` for a linear real reductive group. In the
faithful regular representation \(\rho\) associated to the positive
involution, the matrix of \(g^\dagger g\) is \(\rho(g)^*\rho(g)\).
It is positive definite because \(\rho(g)\) is invertible. Interpolation
on its finite spectrum expresses its matrix logarithm as a real polynomial
in the matrix. Applying the same polynomial in the ambient algebra
shows that the logarithm lies in the image of \(\rho\). The definition
pulls it back along a real linear left inverse to \(\rho\).
Faithfulness and the matrix identities for the logarithm give
\[
Z^\dagger=Z,\qquad \exp Z=g^\dagger g,\qquad Z=\operatorname{logGram}(g).
\]
The matrix identity \(\log(\exp X)=X\) for symmetric \(X\) also proves
uniqueness among elements fixed by the involution.

To prove Lie algebra membership, the proof diagonalizes \(\rho(g^\dagger g)\).
The matrix curve for \(\exp(t Z)\) has diagonal coordinates \(\lambda_i^t\)
in this basis. Each equation defining the real algebraic hull pulls back,
through the linear left inverse and the diagonal coordinate map, to a
multivariate polynomial. It vanishes on all nonnegative integer powers
because \(g^\dagger g\) belongs to the hull. The polynomial power lemma
in `Langlands.Group.PositivePowerPolynomial` therefore gives vanishing on
every real power. The continuous curve starts at the identity, so its
preimage of the open and closed subgroup representing \(G\) is all of
\(\mathbb R\). This is the defining criterion for \(Z \in \mathfrak g\).

The local smooth extension of the matrix logarithm from
`Langlands.Algebra.MatrixPositiveLog` gives an ambient smooth extension
of `logGram` by composition with \(a\mapsto\rho(a^\dagger a)\) and the
linear left inverse.

The hull argument formalizes the positive-power step of Wallach,
*Real Reductive Groups I* (Academic Press, 1988), Lemma 2.1.5, using the
real polynomial functions in the definition of `RealReductiveGroup`.
