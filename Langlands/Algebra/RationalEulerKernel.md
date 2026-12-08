# The constant kernel of a shifted quadratic Euler operator

Let \(K\) be the fraction field of \(F[X_i\mid i\in I]\), with \(I\) finite, and let \(D_i\) be \(F\)-derivations with \(D_i X_j=\mathbf{1}_{i=j}X_j\). Fix \(\omega_i\in F\) such that
\[
\sum_{i\in I}(e_i^2+\omega_i e_i)=0,\qquad e\in\mathbb Z^I,
\]
forces \(e=0\). `RationalEulerKernelStatement` asserts that any \(z\in K\) annihilated by \(\sum_i(D_i^2+\omega_i D_i)\) belongs to \(F\).

Write \(z=p/q\) and fix a monomial order. On the polynomial ring \(D_i\) multiplies the coefficient of \(X^u\) by \(u_i\). Differentiating \(zq=p\) and clearing \(q^3\) in the equation for \(z\) gives a polynomial identity. At the sum of the leading exponent of \(p\) and twice the leading exponent of \(q\), its coefficient is
\[
\operatorname{lc}(q)^2\operatorname{lc}(p)\sum_i(e_i^2+\omega_i e_i),
\quad e=\deg(p)-\deg(q).
\]
For nonzero \(p\) the hypothesis forces the two leading exponents to coincide. Subtracting \(\operatorname{lc}(p)/\operatorname{lc}(q)\) from \(z\) preserves the equation and cancels that leading coefficient in the numerator. The same coefficient identity applied to the difference forces its numerator to vanish. The argument derives the kernel directly from the monomial coefficient formula and the product rule.
