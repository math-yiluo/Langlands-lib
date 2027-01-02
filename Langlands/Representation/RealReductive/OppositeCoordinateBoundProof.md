# Bounding the opposite coordinate by compact representatives

`oppositeCoordinateBound` uses the compression determinant and the split coordinate estimate in `LanglandsClassification.OppositeRadicalGrowth` and `LanglandsClassification.OppositeXiIntegrability`.

## An upper bound on the split coordinate

Write $H(n)$ for `inductionSplitCoord` and put $a(n)=\rho(H(n))$. The first lemma bounds each sublevel set of $a$ in a compact subset of the opposite radical. Under successive integer steps of the regular split contraction, every $n$ eventually enters a fixed compact logarithmic ball. If the first entrance is at step $j+1$, the shell estimate gives
\[
\delta(j+1)/2-B\le a(n),\qquad \delta>0.
\]
An upper bound on $a(n)$ therefore bounds the entrance time. The union of the corresponding finitely many inverse images of the ball, including the ball at step zero, is compact.

## A lower bound on the determinant

For $k$ in the maximal compact subgroup, compress $\operatorname{Ad}(k^{-1})$ from the opposite nilradical back to it by trace duality against the nilradical. The square $f(k)$ of the determinant is continuous by its matrix formula. Suppose $k^{-1}g$ belongs to the inducing subgroup $S$. If $X$ is in the kernel, $\operatorname{Ad}(k^{-1})X$ belongs to the parabolic subalgebra by `mem_parabolicSubalgebra_iff_traceForm_nilradical`. It is nilpotent in the ambient algebra, hence belongs to the nilradical by minimality. As $g^{-1}k\in S$ normalizes the nilradical, $\operatorname{Ad}(g^{-1})X$ also belongs to it. The intersection hypothesis forces $X=0$.

Thus $f$ has a positive lower bound $b$ on the compact fiber of representatives of $gS$. Remove the closed set $\{k:f(k)\le b/2\}S$ to get an open neighborhood of $g$. Whenever $ns$ belongs to this neighborhood, write $n=kr$ with $r\in S$. Then
\[
b/2 < f(k) = \exp(-4a(n))
\]
by `oppositeAdCompression_det`. This yields the required upper bound on $a(n)$ and hence the compact set of opposite coordinates.
