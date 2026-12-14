# Height and Dieudonné rank of an abelian scheme over an algebraically closed field

For an abelian scheme of dimension $g$ over an algebraically closed field, `pDivisibleGroup_hasHeight` proves that its tower has height $2g$. At level $n$ the coordinate rank is the native rank of the finite group scheme by `finiteLevel_finrank_eq_levelRank`. Its defining pullback reduces the calculation to the rank of multiplication by $p^n$ at the identity.

Choose a symmetric ample line bundle. Multiplication is finite flat and pulls the bundle back to its $(p^n)^2$-th tensor power. The polarized finite flat rank theorem therefore gives $(p^n)^{2g}$, as required.

In characteristic $p$, `dieudonneBasis` uses the height comparison of a supplied Dieudonné realization to choose an integral basis indexed by $2g$ coordinates. `dieudonneDual_finrank` gives the same dimension for the dual rational space since both extension of scalars and duality preserve rank here.
