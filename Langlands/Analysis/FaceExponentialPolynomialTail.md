# Exponential-polynomial tails on rays

`exponentialPolynomialTailBound` concerns terms \(p_i(t)e^{z_i t}\), with complex polynomials of degree at most \(d\) and \(\operatorname{Re} z_i\leq-\delta<0\). Suppose the terms are absolutely summable at the \(d+1\) real nodes \(T,T+1,\ldots,T+d\). For each \(t\geq T+d\) they are absolutely summable and their sum of norms is bounded by
\[
C(1+|t|)^d e^{-\delta(t-T-d)}
\]
with a constant independent of \(t\). `tendsto_tsum_exponentialPolynomialTail` gives convergence to zero of the complex sum as \(t\) tends to \(+\infty\).

Lagrange interpolation expresses \(p_i(t)\) in terms of its values at the nodes. Each fixed Lagrange basis polynomial has degree at most \(d\), so its norm is bounded by its sum of coefficient norms times \((1+|t|)^d\). At node \(T+k\) the exponential relating the term there to its interpolated contribution at \(t\) has norm \(e^{\operatorname{Re}z_i(t-T-k)}\). This is at most \(e^{-\delta(t-T-d)}\). The resulting majorant is a sum over the finitely many nodes of the original summable families, with fixed nonnegative weights. Polynomial growth times exponential decay then gives the limit.

The estimate is derived by interpolation for use on rays in the face expansions of Langlands, *On the classification of irreducible representations of real algebraic groups*, §4, formulas (4.3)–(4.4), UBC typeset p. 64. [Langlands, UBC typeset edition](https://sunsite.ubc.ca/DigitalMathArchive/Langlands/pdf/irred-ps.pdf)
