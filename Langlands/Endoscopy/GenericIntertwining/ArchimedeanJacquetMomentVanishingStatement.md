# Twisted derivatives of determinant moments

`SmoothModel.JacquetMomentVanishing` is a generalized Whittaker property
for the moments in `JacquetMomentShift`. Fix a parabolic pair \(P\), a
determinant index \(j\), and a real Lie algebra element \(D\). There is
an integer \(m\) with the following property.

Take a generic cell with character \(\chi\), a unitary inducing
representation \(\sigma\), and a smooth Whittaker form \(\omega\). Assume
absolute convergence of the ordinary Jacquet integral for every smooth
section at \(x\). Set \(y=x+4j\rho_P\). For every
\(e\in P.\mathrm{nilradicalCoeffSpace}\ j\) and smooth section \(F\)
at \(y\), the moment
\[
 J_e(F)=\int e(n^{-1}k)\,\omega(F(n^{-1}k))\,\chi(n)^{-1}\,d\mu(n)
\]
converges absolutely. The integration uses the cell domain, its inclusion
into the character subgroup and \(k=\texttt{c.long}\).

Let \(X_i\) be any finite list of homogeneous real Lie algebra directions,
\([D,X_i]=w_i X_i\) with \(w_i\in\mathbb Z\). Assume that the curves
\(a_i(t)=\exp(t X_i)\) lie in the character subgroup and that
\(\chi(a_i(t))\) has derivative \(\psi_i\) at zero. For every word
\(i_1,\ldots,i_s\) of total weight greater than \(m\),
\[
 J_e\big((d\pi_y(X_{i_1})-\psi_{i_1}I)\cdots
        (d\pi_y(X_{i_s})-\psi_{i_s}I) F\big)=0 .
\]
Here \(\pi_y\) acts by left translation on the smooth induction.
The weight bound is uniform in the exponent, character and inducing data.
For positive weights it implies vanishing for every sufficiently long word.

The statement comes from differentiating the ordinary Whittaker identity
on products \(eF\) using `indDerivative_momentMul`. Each twisted derivative
transfers to a negative left derivative of \(e\). Products of these
coefficient operators have bounded possible weights because the coefficient
space is finite dimensional. This argument concerns the convergence locus.
It makes no assertion of analytic continuation.
