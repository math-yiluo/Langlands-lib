# Finite matrices in diagonal expansions of Cartier covectors

`Diagonal.InSquare a n` means $a_{ij}=0$ as soon as either index reaches $n$. In that case `Expands.eq_squareSum` identifies the covector of a diagonal expansion with the finite sum of spikes at $j$ carrying $a_{ij}X^{1/p^i}$ over the square. By `ray_coeff` one may use rays of length $n$. The two diagonal partial sums, once their lengths reach $n$, give the two triangles $j\le i$ and $i<j$. Eventual equality of each coefficient with the limit proves the formula.

`squareSum_injective` recovers the matrix from this covector under the same support bound. The proof first allows different bounds on the two indices. If $m$ is the last included covector index, reversing a Witt vector of length $m+1$ places its constant coefficient at $m$. That coefficient is additive, so the covector entry at $m$ is the ordinary series sum over $i$ at $j=m$. Distinct exponents separate its coefficients. Cancelling the recovered spikes in the covector group gives the induction step on the number of columns.

These are finite support consequences of the diagonal construction in `CartierCovectorDiagonals`. They allow one to compare expansions in opposite orders of two series variables without treating general Witt coordinates as additive.
