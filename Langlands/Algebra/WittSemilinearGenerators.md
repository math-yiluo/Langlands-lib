# Fixed generators over Witt vectors

For an algebraically closed field $k$ of characteristic $p$, let $W=W(k)$ and let $σ$ be its Witt Frobenius. `span_fixed` proves that the fixed elements of any surjective $σ^{-1}$-semilinear endomorphism $V$ of a finitely generated $W$-module span the module over $W$. This is a linear algebra consequence of `langSurjective_lift_gl` for use with Verschiebung on primitive covectors.

`changeFamily` multiplies a column of module elements by a matrix on the left. If $v$ generates, so does $Vv$ by surjectivity. Choose matrices $A,B$ with $Av=Vv$ and $B(Vv)=v$. On $w=(v,0)^t$ the block matrix
$$ C=\begin{pmatrix} A&1\\1-BA&-B\end{pmatrix} $$
sends $w$ to $Vw$. Interchanging $A$ and $B$ gives its inverse. This enlargement avoids any freeness assumption on the module.

`exists_matrix` identifies the residue field via the zeroth Witt coordinate, checks that Frobenius reduces to the $p$-power map, and uses completeness at the maximal ideal $(p)$ to obtain an invertible $Y$ with $σ(Y)=YC$. Then $V(σ(Y)w)=YVw=YCw=σ(Y)w$. Applying the inverse matrix expresses the original generators in the span of these fixed entries.
