# Leading coefficients of shifted Γ₁ products

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.5.15, printed pp. 1085–1087, use a pointwise interpolation condition (1)
and the residues of Γ₁ to obtain (4). `GammaOneLeadingStatement` isolates this
step for a complex normed space \(V\).

For an integer \(k\), put \(w(k)=(-1)^k/2\), and put \(w=0\) elsewhere.
The first two clauses identify `gammaOneP` at integers with `gammaOneResidue`
and give \(w(s+2k)=w(s)\). Since `gammaOneP` is defined by
\(p(s)=w(s)\operatorname{sgn}(\Re s)\), this gives the equal-sign and
opposite-sign cases of (2), with \(p(0)=0\).

A `GammaMonomial` is a finite set \(b\) of pairs \((a,y)\) of continuous
complex linear forms and shifts. In the source the forms come from a basis
and are distinct, so this forgets precisely the order of the pairs. Neither
independence nor imaginary shifts are needed here. Write
\(P_b(z)=\prod_{(a,y)\in b}\Gamma_1(a(z)+y)\), using `gammaOneReg` from
`GammaOne` for the removable value at zero. The third clause expresses the
coefficient in (3) as a punctured limit for \(a(\mu)\ne0\) in every factor,

\[
\lim_{s\to0,\ s\ne0}s^{|b|}P_b(z+s\mu)
 = T_b(z,\mu) = \prod_{(a,y)\in b}\frac{p(a(z)+y)}{a(\mu)}.
\]

For a finite family \(u_j=\sum_{b\in B_j}c_{jb}P_b\), `GammaOneSelectorAt`
requires analytic germs \(e_j,g\) at \(z\) with \(e_j(z)=\delta_{jj_0}\)
and \(g=\sum_j e_j u_j\) near \(z\) wherever all factors avoid the nonzero
integers. This uses only the chosen tuple of (1) at a point outside the
exceptional set. Agreement at poles is irrelevant. If every product has
the same positive length \(n\) and \(\mu\) avoids the kernel of every form
in the family, the last clause gives (4),
\(\sum_{b\in B_{j_0}}c_{j_0 b}T_b(z,\mu)=0\).
The further deduction that \(u_{j_0}=0\) requires a separation argument.
