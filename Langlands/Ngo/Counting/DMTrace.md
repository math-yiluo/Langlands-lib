# Compact traces on coarse schemes for twisted stack counts

`DMTraceStatement` gives a coarse scheme form of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Proposition 8.1.6, pp. 136–138,
and the lattice quotient formula of Proposition 8.1.13 and its variation
in degree, p. 140.

Let \(D\) be a Deligne–Mumford stack with quasi-compact diagonal over a
finite field \(k\), with coarse scheme \(X\) locally of finite type.
Take a commutative group scheme \(G\) locally of finite type acting on
\(X\) and a `GeometricStackAction` on \(D\) inducing this action on
geometric classes. Write \(c:G(\bar k)\to\pi_0(G_{\bar k})\) for the
component projection and \(\sigma\) for geometric Frobenius. For a
\(\sigma\)-invariant character \(\chi\) on \(G(\bar k)\), define
\[
 M_n(\chi)=|(\ker c)^{\sigma^n}|
 \sum_{[z]\in\pi_0(\mathrm{Twists}_n)}
 \frac{\chi(p_z)}{|\operatorname{Aut}(z)|}.
\]
Here `Twists` is the fixed transporter groupoid of `DMComparison` and
\(p_z\) is the label on its structure isomorphism. All inner stack
arrows enter the denominator. The prefactor in
`GeometricStackAction.degreeMass` counts the fixed neutral points.

Let \(\ell\) be prime different from the characteristic. In both cases
below the statement includes finiteness of these groupoids for every
positive \(n\).

* Suppose \(G\) and \(X\) have finite type and \(X\) is separated.
  For every invariant component character \(\kappa\) with values in
  \(\overline{\mathbf Q}_\ell^\times\), the assertion is
  \[
   M_n(\kappa\circ c)=\sum_i(-1)^i\operatorname{Tr}(F_i^n),
  \]
  where \(F_i\) is geometric Frobenius on the simultaneous translation
  eigenspace for \(\kappa\circ c\) of \(H^i_c(X_{\bar k})\).
* Suppose the component group is finitely generated and geometric
  stabilizers for the action on \(X\) are quasi-compact. Let a discrete
  subgroup \(L\) give represented quotients \(Q=G/L\) of finite type
  and \(Y=X/L\) separated of finite type. The assertion supplies the
  descended action. For an invariant character \(\chi\) with values in
  \(K^\times\) trivial on \(L(\bar k)\), and a field isomorphism
  \(e:\overline{\mathbf Q}_\ell\simeq K\), it supplies an invariant
  component character of \(Q\) inducing \(\chi\) via \(e\). Now
  \(M_n(\chi)=e(\sum_i(-1)^i\operatorname{Tr}(F_i^n))\) for geometric
  Frobenius on the corresponding eigenspaces of \(H^i_c(Y_{\bar k})\).

In each case the operators are chosen before the extension degree.
`DMComparisonStatement` transfers the count to the coarse action, with
the same character and normalization. `DegreeSchemeStatement` and
`DegreeLatticeStatement` give the corresponding trace expressions.
The cohomology in these formulas is that of the indicated schemes.
A comparison with compact supports defined directly on a stack is a
separate cohomological assertion.
