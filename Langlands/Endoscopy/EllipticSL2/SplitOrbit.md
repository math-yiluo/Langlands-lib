# Regular split trace fibres in SL₂

For $t\in F^\times$ with $t\ne t^{-1}$, let `splitRep t` be $\operatorname{diag}(t,t^{-1})$. Over any field, `conj_splitRep` diagonalizes every determinant-one matrix of trace $t+t^{-1}$ by a determinant-one change of basis. Hence `splitOrbit_eq_trace` identifies the rational conjugacy class of **any** such matrix with the entire trace fibre. This proves the split case of the calculation in Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*, §2.2, p. 53.

Write $s=t^{-1}$ and $\delta=\left(\begin{smallmatrix}a&b\\c&e\end{smallmatrix}\right)$. For $a\ne s$ take columns $(a-s,c)$ and $(b,e-t)$. Their determinant is $(s-t)(a-s)$. For $a=s$ take $(b,e-s)$ and $(a-t,c)$, with determinant $(s-t)(a-t)$. The trace and determinant equations show that the first and second columns have eigenvalues $t$ and $s$, respectively. Dividing the second column by the determinant gives the required conjugating element.

Over a proper normed field the trace fibre is closed. Applying `TraceFormula.isClosedEmbedding_twistedOrbitFunction_id` gives `splitOrbit_closedEmbedding` for the orbit map on the left centralizer quotient. The off-diagonal entries of a matrix commuting with `splitRep t` vanish by $t\ne s$, so conjugation by $\operatorname{diag}(u,1)$ fixes that centralizer pointwise. This last assertion is `dilate_centralizer_splitRep`.
