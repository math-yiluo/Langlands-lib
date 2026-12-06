# Gamma regularization of the complex rank-one chart with fixed circle weight

`diagonalCircle` puts the two opposite unit complex phases on the diagonal of a compact matrix. For a polynomial of the compact chart coordinates that transforms by weight \(\ell\) under its left action, `exists_differentiable_compactChartIntegral_of_weight` continues the rank-one integral from \(\operatorname{Re}(u)>0\) after multiplication by \(\Gamma(u+|\ell|/2)^{-1}\). This is the reciprocal Gamma factor used for the complex local normalization of a pair of characters. [Mœglin–Waldspurger, §I.1, p. 607](https://www.numdam.org/articles/10.24033/asens.1595/)

In each chart monomial, let \(p,q\) count powers of \(z,\bar z\), and let \(b,e\) count off-diagonal factors of positive and negative left weight. The compact denominator degree is \(m=p+q+b+e\). The diagonal factors have weights \(-1\) for \(z\) and \(1\) for \(\bar z\). Fourier coefficient extraction along the diagonal circle keeps the terms with \(q+b-p-e=\ell\).

Angular integration in the field coordinate makes the moments with \(p\ne q\) vanish. When \(p=q\), the residual degree \(m-p-q\) is \(|\ell|+2\min(b,e)\). The diagonal moment has a Gamma factor at \(u+(m-p-q)/2\). Dividing by the Gamma factor at \(u+|\ell|/2\) gives a polynomial by the Gamma recurrence. The finite sum of these regularized moments is entire.
