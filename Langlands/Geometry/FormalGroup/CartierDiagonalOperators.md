# Operators on diagonal expansions

The module treats three operations on a full covector $z$ with `Expands p a z`. If $z'$ has an expansion with the matrix in the right column, the indicated operation sends $z$ to $z'$.

| Operation | Entry of the new matrix at $(i,j)$ |
| --- | --- |
| Frobenius | $a(i+1,j)^p$ |
| Series substitution $X\mapsto X^p$ | $a(i+1,j)$ |
| Verschiebung | $a(i,j+1)$ |

`fixedAlg` and `familyDilate` are algebra maps on families used to prove convergence for constant sequences and for substitution. In the latter case the coefficient formula for substitution commutes with both evaluation and the limit.

The proof of `Expands.row_shift` applies to an additive operator acting entrywise that preserves convergence, kills the monomials in row zero and moves all other rows toward zero by one. Under this operation the first diagonal of the horizontal sum becomes the first diagonal of the vertical sum. The two remaining lists of diagonals match after shifting the indices by one. The lemma `transport` compares the resulting partial sums with this single extra term on the appropriate side. It uses uniqueness of shifted limits and then cancels the extra term. Frobenius and substitution both satisfy the hypotheses by the formulas for monomials. Verschiebung uses the same argument with the roles of the lists exchanged and with the shift on the covector positions.

These transformations are chosen to match the matrix identities of `CartierDual.entry` and the adjoint operators in Fontaine, *Groupes p-divisibles sur les corps locaux*, Chapter III, §5.2, pp. 155–157.
