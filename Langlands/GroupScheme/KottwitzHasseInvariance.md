# Hasse signs of local Killing forms

`KottwitzHilbert.relative_eq_of_diagonals` takes two groups over the
same nonarchimedean local field of characteristic zero, with one chosen
Killing diagonal for each. Suppose the products of their coefficients,
negated on nonzero entries and set to $1$ on zero entries, agree modulo
squares. Then the corrected relative sign computed on any other pair
of Killing diagonals equals the product of the two chosen Hasse signs.

For each group the lengths of its two diagonals agree by dimension.
Apply `filled_diagonal_isometry` and conjugate its linear equivalence
by the field equivalence with a small model. In these new coordinates
the equivalence is an isometry of weighted sums of squares with unit
weights. `Theta.exists_prod_eq_prod_mul_sq` compares their determinant
classes. `Theta.diagonalHasseInvariant_eq_hasseInvariant` identifies both
Hasse products with the Hasse invariant of the same form. The binary
norm test allows the individual factors to be computed on the small
model.

The square-class comparison for each group transfers the assumed
agreement between groups to the new pair. Write $A,B$ for the products
of the new coefficients. Bimultiplicativity gives $(A,B)$ for the mixed
terms. The identity $(x,x)=(x,-1)$ gives $(B,B)$ for the self-pair terms.
The equality $A=Bu^2$ makes their product trivial. Substitution of the
two Hasse invariances now gives the formula.
