# Coefficient extraction on interior face rays

Fix an interior split direction \(H\) and a finite set \(B\) of exponents whose values at \(H\) are distinct and have real part zero. Let \(f\) have a face expansion with finitely many leading exponents in the sense of `CoefficientExpansion.HasFiniteLeadingExponents`. Assume every leading exponent has nonpositive real part at \(H\) and every active exponent with real part zero there belongs to \(B\). `exists_normalizedFaceRay_samples` recovers the degree-\(d\) coefficient of the ray polynomial of a selected \(\nu\in B\). For \(a=(k_1,m,k_2)\), write
\[
F_a(t)=e^{t\rho_P(H)}f(k_1\exp(tH)m k_2).
\]
There are finitely many shifts \(S\) and weights \(w_u\) such that the recovered coefficient is
\[
\lim_{t\to+\infty} e^{-t\nu(H)} \sum_{u\in S} w_u\,\frac{F_a(t+u)}{(t+u)^d}.
\]
The shifts and weights depend only on \(H\), \(B\), and \(\nu\). They work for every such expansion, every \(a\), and every \(d\) bounding the degrees of its real-part-zero ray polynomials at \(a\).

`rayPolynomial` groups multivariate monomials by total degree after restriction to \(tH\). At \(H\) every positive root has positive value, so a nonzero shift by a sum of positive roots reduces the real part by at least the minimum positive root value. Together with the finite set of leading exponents, this gives a uniform negative margin for the other active exponents and shows that the real-part-zero set is finite. Absolute convergence along the ray at finitely many large parameters, together with the expansion's degree bound, lets `tendsto_tsum_exponentialPolynomialTail` discard the terms with that margin. The ray polynomial of an inactive exponent vanishes at every real parameter, so it is zero. `faceRayCoefficientExtraction` then recovers the desired coefficient from the finite sum indexed by \(B\).

This radial limit applies to the normalized standard-face expansions of Langlands, *On the classification of irreducible representations of real algebraic groups*, §4, formulas (4.3)–(4.4). The use of a highest-degree coefficient of an exponent with vanishing real part follows the construction of \(\Phi\) in Lemma 4.10. [Langlands, UBC typeset edition](https://sunsite.ubc.ca/DigitalMathArchive/Langlands/pdf/irred-ps.pdf)
