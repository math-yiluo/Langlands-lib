# The second transfer factor near zero

The character expansion in AGIKMS Appendix D.4, pp. 188–189, motivates comparing group and Lie algebra transfer on exponential pairs. This is an auxiliary local estimate for the Langlands–Shelstad factor (3.3) as defined in `TransferFactor.Toral`.

Fix a field extension \(K/F\) with \(K\) a characteristic-zero ultrametric normed field. Fix a Galois action on an abelian group, a finite root set \(R\), and continuous \(\chi\)-data on it. There is a common \(\varepsilon>0\) for all \(a\)-data and rational torus points \(\gamma\) satisfying, for every \(\alpha\in R\),
\[
 \lVert a_\alpha\rVert<\varepsilon,\qquad
 \sum_{n\ge0}\frac{a_\alpha^n}{n!}=\alpha(\gamma).
\]
Here the series is required to converge in \(K\) to the indicated value. Then
\[
 \lVert\alpha(\gamma)-1\rVert=\lVert a_\alpha\rVert,\qquad
 \chi_\alpha\big((\alpha(\gamma)-1)/a_\alpha\big)=1 .
\]
In particular \(\Delta_{II}=1\) for every choice of the finite set of excluded roots. The radius may depend on the chosen characters.
