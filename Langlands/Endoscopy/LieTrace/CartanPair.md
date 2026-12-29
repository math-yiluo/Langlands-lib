# Two-test coefficients on a regular Cartan

In V.1(b)–(d), pp. 61–62 of *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), Waldspurger discusses variation, support and growth of the two-test weighted integral. The present statement treats variation and support along a fixed Cartan, then derives absolute integrability from the growth estimate.

Fix a connected reductive group over a characteristic-zero nonarchimedean local field, Arthur heights and a kernel with coherent group and torus measures. The kernel supplies the measures only. Fix a regular semisimple \(x\) whose stabilizer lies in the indicated Levi. On its Lie centralizer \(\mathfrak t\), `cartanPair` is the [two-test integral](WeightedPair.md) with full stabilizer quotient at every regular \(z\), extended by zero elsewhere.

`CartanPairStatement` gives a compact subset of \(\mathfrak t\) containing the support for a fixed first test and **all** second tests. The coefficient is measurable on the whole Cartan and locally constant at every regular point there. These conclusions require no estimate at singular points.

For this coefficient \(J\), `CartanLogBound` means that some \(c>0\) and natural number \(n\) satisfy
\[
 \lVert J(z)\rVert \le c\max(1,-\log |D^G(z)|_F)^n
\]
for all regular \(z\) in this Cartan. Under this additional hypothesis the coefficient is absolutely integrable against every additive Haar measure on \(\mathfrak t\). The statement does not establish the pointwise estimate or variation transverse to the Cartan.
