# Highest-degree coefficients on a ray

Suppose \(f(t)=\sum_i p_i(t)e^{z_i t}+r(t)\) for all sufficiently large real \(t\). Assume there are finitely many distinct \(z_i\), all with real part zero, that the complex polynomials \(p_i\) have degree at most \(d\), and that \(r(t)\) tends to zero. `faceRayCoefficientExtraction` recovers the coefficient of degree \(d\) of \(p_j\) by the limit
\[
\lim_{t\to+\infty}e^{-z_jt}\sum_{u\in S} w_u\,\frac{f(t+u)}{(t+u)^d}.
\]
The finite set of shifts \(S\) and the weights \(w_u\) depend only on the list of exponents and the selected index \(j\). In particular, they can be used for a family of functions with varying polynomials and remainders.

The distinct exponentials are linearly independent by `PolyExpLimit.ev_eq_zero_of_forall`. Finitely many evaluation maps therefore separate their coefficient vectors. A linear left inverse to this sampling map gives weights with \(\sum_u w_u e^{z_i u}\) equal to one for \(i=j\) and zero otherwise. Polynomial reflection expresses \(p_i(t+u)/(t+u)^d\) as evaluation at \(1/(t+u)\), giving the degree-\(d\) coefficient in the limit. The factors \(e^{(z_i-z_j)t}\) have norm one, so multiplication by these factors preserves convergence to zero of the terms killed by the weights. The shifted and normalized remainder tends to zero by the same norm argument.

This is a finite-sampling argument for the highest-degree terms in the ray restriction of the normalized face expansions in Langlands, *On the classification of irreducible representations of real algebraic groups*, §4, formulas (4.3)–(4.4) and the construction of \(\Phi\) in Lemma 4.10. [Langlands, UBC typeset edition](https://sunsite.ubc.ca/DigitalMathArchive/Langlands/pdf/irred-ps.pdf)
