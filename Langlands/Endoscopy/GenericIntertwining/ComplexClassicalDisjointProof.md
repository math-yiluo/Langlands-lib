# Weyl necessity for complex symplectic and odd orthogonal principal series

`bcPrincipalSeriesDisjoint` proves `BCPrincipalSeriesDisjointStatement` for both families and all ranks. The argument compares the distributions of the normalized inductions using `AbelianLeviEquivalence`. It requires neither a classification of irreducible representations nor an intertwining relation for packets.

## Real points and the Borel pair

The original realization `bcComplex` uses the full isometry group as its polynomial hull. In the odd orthogonal case `bcFull` adds the real and imaginary parts of $\det X-1$ to its equations. These are polynomial functions because the complex-valued functions with polynomial real and imaginary parts form a subring. The determinant of the matrix of coordinate functions belongs to this subring and evaluation commutes with the determinant. The resulting hull is exactly the subgroup of points. Its connectedness from `ComplexClassicalConnected` gives `IsConnectedRealPoints`.

The involution, embedding and group of points are unchanged. `fullBorel` uses the original split subspace and regular element. The norm-one subgroup is the whole group by `bc_zeroGroup`. The induced representations in the comparison theorem agree definitionally with the original principal series.

## The inducing term

The Borel Levi consists of diagonal matrices and is commutative. Its character for a tuple $\chi$ is the product of the $\chi_i$ applied to the first $n$ diagonal entries. Write a Levi element as $m\exp X$ using its norm-one part and split coordinate. The operator trace of the one-dimensional inducing representation on $m$ is its scalar, by the orthonormal basis formula. The split matrix $X$ is diagonal with real entries. On a positive real exponential $\exp x$ the angular factor of a character with exponent $s$ is one and the character value is $\exp(2sx)$. Multiplying over the coordinates yields exactly the exponential of `bcExponent` on $X$. This identifies the inducing term with the stated Levi character. Unitarity of the norm-one inducing representations follows by multiplying the coordinate norm equalities.

## Recovering the signed permutation

`exists_levi_conjugation_of_equivalent` now gives one matrix $g$ conjugating every element of the Levi into the Levi with matching character values. Both diagonal elements in each such pair have the torus parametrization. Choose a permutation $\sigma$ giving a nonzero term in the determinant of $g$. Comparing the corresponding entries of $gD(t)=D(t')g$ gives

$$w_{\sigma(i)}(t')=w_i(t)$$

for every index $i$, where $w_i$ is the diagonal weight. For an index in the first half, its image cannot be a fixed middle coordinate since that weight is constantly one. Thus there is a map $\tau$ of the first $n$ coordinates and a choice of signs such that $t'_{\tau(i)}$ is $t_i$ or its inverse. This map is injective by choosing a tuple equal to $-1$ at only one coordinate and one elsewhere, hence is a permutation. Finally vary just one coordinate of $t$ to identify its character with the corresponding signed character of $t'$. Using $\tau^{-1}$ gives the orientation in `WeylRelated`. In rank zero the same proof supplies the permutation of the empty set.
