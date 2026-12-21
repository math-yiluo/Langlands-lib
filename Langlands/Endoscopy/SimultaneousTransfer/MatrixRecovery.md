# Uniform control of conjugates near a diagonal matrix

Suppose $A$ is a continuous family of invertible matrices with locally compact parameter space. At a fixed parameter $p$ let $A(p)$ be diagonal, with entries $a_i$. For nearby parameters $w$ where $A(w)$ is diagonal, write $b_i=b_i(w)$ for its entries. We prove an elementary interpolation lemma for use in bounding orbital integrals. The coefficient field itself need not be locally compact.

Shrink to a compact neighborhood where $b_i\ne b_j$ whenever $a_i\ne a_j$. For each $i$ the polynomial

$$P_i(X)=\prod_{j\, :\, a_j\ne a_i}(X-b_j)/(b_i-b_j)$$

has continuous coefficients, equals one at $b_i$, and vanishes at the entries indexed by other values of $a$. Starting with $Q=0$, process all indices by replacing $Q$ with $Q-P_i(Q-a_i)$. This sets $Q(b_i)=a_i$ and leaves every previously correct entry correct, including those with the same target value. The proof implements evaluation by continuous matrix operations. The relation `Recover` records the intertwining identity under evaluation and is closed under the needed operations.

If $X^{-1}A(w)X$ lies in a given compact set, the resulting $X^{-1}A(p)X$ therefore lies in a compact image of the parameter neighborhood times the set of underlying matrices. Repeating this argument for the inverse family controls the inverses as well. The closed embedding of units into the product of matrices and opposite matrices gives `compact_conj`. Its hypotheses explicitly require diagonality for the matrix and its inverse, as is immediate on a diagonal torus.
