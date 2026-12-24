# Diagonal coordinates for rows of orbital distributions

Let $A$ be an orbital test quotient and $P$ a filter on its regular indices. Write $r_i$ for a family of distributions on $A.Q$ and $g$ for a linear map on distributions. Fix a subspace $L$ of the dual. `RowGermCoordinatesStatement` has two hypotheses.

1. For each test class $f$, the equality $g(r_i)(f)=r_i(f)$ holds eventually on $P$.
2. For every subspace $N$ of the dual, $L\subseteq N$ holds exactly when $g(r_i)\in N$ eventually on $P$.

Taking $N=L$ gives eventual membership in $L$. For a finite basis $b$ of $L$, let $k_{ij}$ be the $j$th coordinate of $g(r_i)$ in $b$. The definition `rowGermCoord` assigns zero outside the subspace.

`RowDiagonalLaw` gives a linear choice of an actual test for every tuple $c$, with evaluations $c_j$ on $b_j$ and regular row values $\sum_j k_{ij}c_j$ eventually. For any test class $f$ the identity
$$
 r_i(f)=\sum_j k_{ij}c_j
$$
holds eventually if and only if $b_j(f)=c_j$ for every $j$. Two tuples give the same germ exactly when they are equal.

For a basis $a$ of any larger subspace, the coordinates of $g(r_i)$ in $a$ are eventually given by the sum of $k_{ij}$ times the coordinates of $b_j$ in $a$. The larger basis may be infinite. This is the linear algebra underlying the diagonal comparisons in Arthur, *A stable trace formula III*, §3, following (3.4) and (3.7), pp. 33 and 37–38. It allows the stable coefficients to be read in an ordinary basis while retaining the original test space. The two row hypotheses isolate the evaluation and spanning properties needed for this application.
