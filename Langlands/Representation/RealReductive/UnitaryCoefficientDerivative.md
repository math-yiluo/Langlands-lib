# Derivatives of unitary coefficients along a contracting ray

Write \(c_{y,x}(g)=\langle y,\pi(g)x\rangle\) with the inner product linear in \(x\).
Differentiating \(\langle\pi(\exp(tX))y,\pi(\exp(tX))x\rangle=\langle y,x\rangle\) at zero moves \(d\pi(X)\) to the test vector with a minus sign. Covariance of the Lie derivative then gives
\[
c_{y,d\pi(X)x}(ma)=-r\,c_{d\pi(\operatorname{Ad}(m)X)y,x}(ma)
\qquad\text{if }\operatorname{Ad}(a)X=rX
\]
for real \(r\). The derivative vectors belong to the same Harish-Chandra space.

The proof of `adjoint_exp_smul_of_lie_eq_smul` uses the identity between \(\operatorname{Ad}(\exp(tH))\) and \(\exp(\operatorname{ad}(tH))\). Each power of \(\operatorname{ad}(tH)\) acts on an eigenvector by the corresponding scalar power, and continuous linear evaluation commutes with the series sum. In particular \([H,X]=-\alpha X\) gives \(r=e^{-\alpha t}\).

`UnitaryCoefficientDecayOnContractingRay` uses any complex normalization \(s(t)\). An eventual bound \(C t^q e^{\beta t}\) on the norm of the normalized coefficient with derivative on the test vector gives the bound \(C t^q e^{-(\alpha-\beta)t}\) when the derivative is on the source vector. The proof squeezes this second norm to zero when \(\beta<\alpha\).

The estimate gives a unitary coefficient version of the strict exponent shift of opposite unipotent directions used in Langlands, *On the classification of irreducible representations of real algebraic groups*, §4, formulas (4.6)–(4.8), UBC typeset pp. 66–68. [Langlands, UBC typeset edition](https://sunsite.ubc.ca/DigitalMathArchive/Langlands/pdf/irred-ps.pdf)
