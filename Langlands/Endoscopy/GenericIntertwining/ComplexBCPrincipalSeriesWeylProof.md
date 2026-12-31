# Weyl invariance of the unitary principal series in types B and C

`bcPrincipalSeriesWeyl` proves `BCPrincipalSeriesWeylStatement b n` for $\mathrm{Sp}_{2n}(\mathbb C)$ and $\mathrm{SO}_{2n+1}(\mathbb C)$. Given a unitary tuple and any signed permutation of it, there is a surjective complex linear isometry intertwining the corresponding normalized inductions. This is the Weyl invariance in Wallach, *Cyclic vectors and irreducibility for principal series representations* (1971), Theorem 3.4, p. 112, in these matrix models. The proof uses the induced character distribution and finite unitary decomposition. It does not use the local intertwining relation or a packet classification.

## Group and Levi

The Borel labels are injective. The block description of the Levi therefore cuts out exactly the diagonal matrices, which `torusStatement` identifies with the image of `diagonal b`. In particular the Levi is abelian. In the symplectic case `sp_isConnectedRealPoints` supplies the connectedness hypothesis of the character calculation. In the odd orthogonal case the original equations describe the full isometry group. We impose determinant one on this algebraic hull using `detOneGroup`. The antidiagonal Gram matrix is symmetric, so `detOneGroup_connected` applies. `detOnePair_normalizedInduction` identifies the induction in this realization with the one in the statement.

For a vector $X$ in the central split Lie algebra, $\exp X$ lies in the Levi. The signed permutation with every coordinate inverted is realized by conjugation and sends this torus element to its inverse. Centrality forces $(\exp X)^2=1$. Consequently every continuous real character takes a value squaring to one on $\exp X$, placing it in the norm-one subgroup. The split component product theorem then gives $X=0$.

## Character comparison

Write $s(t)_i=t_{\sigma(i)}^{e_i}$ with $e_i\in\{1,-1\}$. If $\chi'_i=\chi_{\sigma(i)}^{e_i}$, the two inversions for a negative sign cancel and reindexing gives

$$\prod_i\chi'_i(s(t)_i)=\prod_i\chi_i(t_i).$$

The character of the norm-one Levi supplies basic data and a regular character function by `ComplexDiagonalInduction`. The split matrices are real diagonal, and `inducingCharacterTerm_diagonal` evaluates the inducing term on `diagonal b t` as the product on the right times the square root of the absolute Levi discriminant at the identity. The same factor occurs for the second tuple. The inverse of the matrix supplied by `exists_semiconj_signed` conjugates `diagonal b t` to `diagonal b (signedTorus σ ε t)`, so this identity compares the terms pointwise.

Unitarity transfers to the second tuple, hence `bcExponent_re` makes both exponents imaginary. `isUnitaryEquivalent_of_conj_inducingCharacterTerm` now gives the intertwining isometry. This uses no regularity condition on the tuple and works for repeated characters. When $n=0$ the products are empty and the same proof applies.
