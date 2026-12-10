# Leading terms of an exponential polynomial

`LeadingExponentialPolynomialStatement` concerns a finite sum of
\(c_i(x)t^{d_i}e^{z_i t}\) with continuous complex coefficients \(c_i\)
and distinct pairs \((z_i,d_i)\). If a coefficient with \(\Re z_i>0\)
is nonzero somewhere in an open phase domain, there are \(\alpha>0\),
an integer \(k\geq 0\), a phase \(x_0\) in that domain and times
\(T_j\to+\infty\) such that the sum at \((T_j+u,x)\), multiplied by
\(T_j^{-k}e^{-\alpha T_j}\), has a nonzero joint limit as
\(j\to\infty\) and \((u,x)\to(0,x_0)\).

The proof maximizes the real exponent and then the degree among the
coefficients that are nonzero somewhere in the phase domain. Along a
subsequence of integer times all the unit complex factors converge.
The limiting phases have modulus one. Linear independence of the top
terms' distinct imaginary exponentials, in
`PolyExpLimit.ev_eq_zero_of_forall`, supplies a fixed real shift of those
times that makes the limit nonzero at a phase with a nonzero top
coefficient. Factoring each shifted term gives the joint limit.
Continuity handles the phase and the small time shift, while the
lower real exponents and degrees vanish under the same normalization.
