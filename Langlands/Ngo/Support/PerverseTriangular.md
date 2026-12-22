# Local cap matrices and the perverse filtration

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§7.6.1–7.6.5 (pp. 126–127), uses the cap action on perverse cohomology and degeneration of the spectral sequence at a geometric point. `PerverseTriangularStatement` gives a matrix criterion for the generator calculation in `TriangularRowsStatement`. It separates perverse orthogonality from the construction of the local action.

Let $B_n$ be perverse objects on $X$. For $x\in X$, `rowCell` is $H^{-i}(B_n)_x$ at row $i$ and column $n$. Suppose the total ordinary stalk of $C$ has an exterior action and a vector space splitting $e$ with these cells. In the intended application $B_n$ is perverse cohomology in degree $n$, so the cell has total degree $n-i$.

`LocalCapMatrix` requires a realization for each generator separately. On a Noetherian space underlying a scheme $Y$ with point $y$, take perverse objects $P_n$, a common integer $c$, a complex $L$, maps $a_n:P_n[-(n+c)]\to L$ and $b_t:L\to P_t[-(t+c)]$, and a morphism $f:L\to L[-1]$. For an input in cell $(i,n)$, the entire row $j$ of the result under $e$ must be concentrated in column $t$ satisfying $t-j=n-i-1$. The coefficient must equal the map on ordinary degree $n-i$ stalks at $y$ induced by
\[
 P_n[-(n+c)]\xrightarrow{a_n}L\xrightarrow{f}L[-1]\xrightarrow{b_t[-1]}P_t[-(t+c)][-1]
\]
under linear identifications of the source and target with the two cells. Only this formula is needed. The maps $a_n,b_t$ need not be specified as mutually splitting, and the criterion permits different comparison isomorphisms for each entry.

Assume an exterior action on each row agreeing on homogeneous inputs with the diagonal row of this calculation. Then the generators satisfy `TriangularGenerators` and their row actions satisfy `RowLowering`. Indeed, $j>i$ forces $n+c<t+c+1$, so perverse orthogonality kills the displayed composite. For $j=i$ the output column is $n-1$. Strictly lower rows are allowed. The criterion assumes the local realizations and the diagonal agreement. It does not construct them for a given abelian fibration.
