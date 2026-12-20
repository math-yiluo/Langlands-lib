# Scalar translation of a compact Cartan expansion

`Cartan.Character` gives sufficient conditions for the scalar comparison
in `ProductRealScalar`. The model for its expansion is the connected
semisimple Harish-Chandra character formula in Kaletha–Mezo,
arXiv:2605.06922v1, Corollary 4.4.5, p. 21. We use the second factor
of the product with the first argument held fixed. For a rank-one
even orthogonal torus the motivating formula is simply a character
monomial with empty root system.

Write $m=\lfloor N_O/2\rfloor$ and $b=N_O\bmod 2$. Number the coordinates
from zero and take the positive roots $e_j-e_i,e_j+e_i$ for $i<j$, with
$2e_j$ added when $b=1$. This orders the half-sum entries $j+b$ increasingly.
`roots` is the product of $1-e^{-\alpha}$ for these roots. For an injection
$p$ of the orthogonal planes into the coordinates, `numerator` is

$$
 \prod_i t_{p(i)}^{\lfloor k_i/2\rfloor}\bigg/\prod_j t_j^{j+b}.
$$

Unused coordinates carry parameter weight zero. `expansion` sums the
quotients after signed permutations, allowing arbitrary complex coefficients.
This allows support on a subgroup of the signed permutations. `Regular`
requires unit modulus, no coordinate fixed by inversion and nonzero
root products for all these substitutions. This restriction also avoids
fixed coordinates when $b=0$.

For $z^2=1$, multiplication by $z$ commutes with every substitution and
preserves all root factors and regularity. `numerator_translate` separates
the scalar power in each product, and `expansion_translate` pulls their
ratio out of the sum. `Character.centre` uses the assumed central covariance
and cancels a nonzero regular value to identify the character of the tested
centre with `scalarCentre` via `Discrete.scalarHalf_eq`.

`Discrete.common_of_cartan` applies `Discrete.scalar_common` with this
identification for every discrete sum. It retains the direct sum and
standard image hypotheses. It also requires the expansion, covariance
and a nonzero value for the actual character restrictions. Neither the
packet construction nor its Harish-Chandra formula is proved here.
