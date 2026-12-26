# Measure class of the unweighted real orbital limit

Write \(B_g(x)=g^{-1}x\theta(g)\) in real points. For a point \(p\) of the real twisted Levi and \(H\) a regular logarithm, let \(x_H\) be the image of \(\exp(H)p\) in the ambient twisted space. Use the Haar measures on the ambient group and the neutral Levi centralizer of \(p\) to form the common Weil quotient in `RealJData`. The unweighted integral \(I_H(f)\) is the integral of \(f(B_g(x_H))\) on this quotient multiplied by the ambient `realDiscriminantRoot` at \(x_H\). Here the character is trivial, and real continuous compactly supported tests are embedded in the complex numbers.

`InducedMeasureClassStatement` assumes eventual absolute convergence for each such test and convergence of \(I_H(f)\) to \(\int f\,dm\) through `regularApproach`, where \(m\) is a regular Borel measure. It also assumes that almost every point for \(m\) belongs to one of finitely many twisted conjugacy classes \(O_i\) represented by \(z_i\).

Then \(m\) is invariant under every \(B_g\). A measurable set \(S\) is \(m\)-null exactly when, for every \(i\) with \(m(O_i)\ne0\), the set of \(g\) with \(B_g(z_i)\in S\) is Haar null. The mass test on a range uses the measure on arbitrary sets, so no separate measurability assumption on the ranges is needed.

For any `FaceChart` \(C\), write \(\nu\) for its restricted product measure and \(P_H\) for its test point. Suppose \(c\geq0\) and for every nonnegative continuous compactly supported \(f\) one has, eventually through regular logarithms in the domain,
\[
 \int f(P_H(u))\,d\nu(u) \le c\,\operatorname{Re} I_H(f).
\]
Then \((P_0)_*\nu\le c m\). This compares unweighted measures before insertion of the limiting densities.

The origin is Arthur, *The local behaviour of weighted orbital integrals*, pp. 255–256, (6.6) and Corollary 6.2. The relevant finite union there is the induced union of orbits. This statement isolates consequences of the unweighted formula. It leaves the construction of that union, the existence of the unweighted limit and the geometric estimate on the regular piece as inputs.
