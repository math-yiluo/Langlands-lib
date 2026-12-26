# From real face coordinates to both weighted orbital limits

`ChartConvergenceStatement` concerns a point \(p\) of the real twisted Levi, a complex character of the ambient real points and Haar measures on the ambient group and the neutral centralizer. It uses `RealJData`, the height compatibility condition, collinearity of each geometric test coroot with its root and the indivisible systems for the geometric, nonzero real and nonzero twisted restricted roots.

There are two further hypotheses.

* For each smooth compactly supported test, sufficiently near zero through regular logarithms, the Levi densities and the original face densities are integrable on the centralizer quotient.
* For each compact \(K\) there are finitely many `FaceChart` pieces indexed for each face \(Q\). For every test supported in \(K\), the quotient integral for \(Q\) agrees near zero through regular logarithms with the sum of the coordinate integrals indexed by \(Q\). The neighborhood may depend on the test and face. The charts are chosen before the test, and the equality of integrals is the only required link to the indexing face.

Then the original and modified perturbation sums tend to `arthurJ` and `weightedJ` respectively. Both functions of the test are continuous and complex linear for the smooth compact test topology. For each compact \(K\) the conclusion gives a family of charts with integrable complex densities \(v_{Qj}\), independent of the test. Write
\[
 L_Q(f)=\sum_j\int v_{Qj}(u)\, f(\operatorname{limitPoint}_{Qj}(u))\,d\mu_{Qj}(u)
\]
using the restricted product measures of the charts. The original value is \(L_{\varnothing}(f)\). The modified value is the sum of the \(L_Q(f)\) multiplied by the respective `comparisonPrime` coefficients of the difference correction family evaluated with the residual bases at zero. There is a single \(B\geq 0\) bounding the sum of the norms of the two values by \(Bb\) whenever \(f\) is supported in \(K\) and \(\lvert f\rvert\leq b\) there, with \(b\geq0\).

The coordinate reduction is motivated by Arthur, *The local behaviour of weighted orbital integrals*, pp. 252–256, in particular (6.4), Lemma 6.1 and Corollary 6.2. The comparison and the real setting come from Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, I, II.1.5 and V.1.3. This is a derived analytic implication. Constructing the changes of variables and comparing the resulting measures with the invariant measure class of the induced orbits are separate geometric problems.
