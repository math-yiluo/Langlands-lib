# Independence of choices in a local sum formula

Ngô’s Corollary 4.9.4 and Proposition 4.9.5 (printed p. 70 of
*Le lemme fondamental pour les algèbres de Lie*) motivate the use of a
local sum to compute the global defect. This module gives an elementary
criterion for extracting the geometric weights from such a formula.

Let each point $x$ have at least one admissible value $n$ in
$\mathbb N$, expressed by $P(x,n)$. Suppose a fixed finite set $B$ has
the following property. For every finite $S$ containing $B$ and every
choice of admissible values, their sum over $S$ equals $\delta$.

`weight_of_finite_sums` chooses values $w(x)$. Comparing the sums on
$B$ and $B\cup\{x\}$ gives $w(x)=0$ for each $x$ outside $B$. Removing
zeros from $B$ now gives the positive support with the same sum.
To prove uniqueness at any $x$, change just its value on
$B\cup\{x\}$ and cancel the sum on the complement of $x$. This includes
points of weight zero and also applies when $B$ is empty.

`geometricWeight_of_finite_sums` applies the criterion separately over
every algebraically closed field and geometric parameter and packages
the choices as a `GeometricWeight`. Both admissibility and the sum
identity are hypotheses. In a cameral application admissibility can be
witnessed by a disc presentation and its Lie defect dimension.
