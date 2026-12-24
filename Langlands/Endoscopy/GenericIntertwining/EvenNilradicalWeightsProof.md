# Nilradical weights in even orthogonal split coordinates

`evenNilradicalWeights` proves the standard endpoint calculation for quasi-split special and full even orthogonal groups over a p-adic field. This supplies the positive restricted weights in the comparison of normalizations of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, §1.7 and Appendix A.6, proof of Proposition 1.7.2. The archimedean application is separate.

## The flag filtration

A matrix from a space with exponents $b$ to one with exponents $a$ respects the filtrations if every nonzero entry at $(i,j)$ satisfies $b_j\le a_i$. The condition is closed under composition. By `ClassicalTits.Even.Geometry.level_basis`, the change of basis from the flag coordinates to the chosen split coordinates intertwines the two levels evaluated at $2$. Equality of powers of $2$ implies equality of their integral exponents in characteristic zero. Thus both the change of basis and its inverse respect the filtrations. Since the raw exponents are the negatives of the cut labels, the block parabolic condition is equivalent to the matrix-entry inequalities in split coordinates. This argument works on either component.

## Detecting both shapes of positive coroot

Let $i<j$ be left indices, and write $i',j'$ for the reversed indices. Use the product

$$
 (1+E_{ij}-E_{j'i'})(1+E_{ij'}-E_{ji'})
 =1+E_{ij}+E_{ij'}-E_{j'i'}-E_{ji'}-E_{ii'}.
$$

In each factor the increment squares to zero and is skew-adjoint for the antidiagonal form. The product preserves the form and is upper triangular with diagonal one. It commutes with the exchange of the middle two coordinates. Indeed the exchange either fixes all four indices or interchanges $j$ with $j'$. Its entries come from the base field, so `ClassicalTits.Even.Geometry.descend` realizes this split matrix by a rational special orthogonal element, even for nonsquare discriminant.

Dominance of the standard level for $e_i-e_j$ and $e_i+e_j$ gives the filtration inequalities at all the displayed entries. Hence the element belongs to the standard parabolic. Its two nonzero entries in row $i$ show that any cocharacter nonnegative on that subgroup satisfies $y_i\ge y_j$ and $y_i\ge -y_j$. These are exactly the two coroot inequalities. For dimension two the index pairs are empty. `ArthurNormalization.nilradicalWeights_of_dominant` now yields the equality for the connected group.

## Both components

The full parabolic uses `stableFlag s`. When this removes a wing following the last cut $m$, `Geometry.wing_same` identifies the two connected Levi subgroups. The realization and exhaustion assertions of `Even.geometry` characterize the split centre by represented cocharacters using only the frame and that connected Levi. Consequently the two flags have the same split centre. The full level differs from the original connected level only in the extension marker, which does not enter this centre.

Use the stabilizing flag’s level for the full group filtration. The connected parabolic for that flag embeds in the full parabolic, so its rational matrices give the same dominance inequalities. Finally `change_center` transfers the resulting identity to the original full Levi datum since both the restrictions and the positivity test depend on the Levi datum through its split centre.
