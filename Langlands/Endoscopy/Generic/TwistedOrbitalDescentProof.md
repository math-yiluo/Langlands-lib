# A compact lift and two quotient integral formulas

`twistedOrbitalDescent` proves `TwistedOrbitalDescentStatement`. For \(m\in V\), write \(C=Z_H(m)\) and \(Z=Z_{G,\theta}(\iota m)\). Use the given measures \(\nu_C,\mu_Z\) on the centralizers and \(q_H,q_G\) on their left quotients. The identity for the raw integrals is
\[
 O^\theta_{\iota m}(P(u,b);q_G)=\delta^{-1}\left(\int_G u\,d\mu\right)O_m(b;q_H).
\]
Apply `exists_compactNormalization_of_isMulRightInvariant` to the compact support on \(C\backslash H\) of the ordinary orbital integrand. Multiply the resulting continuous compactly supported function on \(H\) by \(b(j^{-1}mj)\). Its product \(l\) satisfies
\[
 \int_C l(zj)\,d\nu_C(z)=b(j^{-1}mj),\qquad
 \int_H l\,d\nu=O_m(b;q_H).
\]
The first equality uses centralization and the choice of normalization. The second follows by the quotient integral formula for \(H\).

Set \(K(x,j)=u(x^{-1}\iota(j))l(j)\) and \(a(x)=\int_H K(x,j)\,d\nu(j)\). On the support of \(K\), the second variable lies in the compact support of \(l\), and the first lies in the product of its image under \(\iota\) with the inverse of the compact support of \(u\). Hence \(a\) is continuous and compactly supported. Pull the \(Z\)-average of \(a\) back to \(C\) by the measure-preserving isomorphism \(e:C\to Z\) with \(e_*\nu_C=\mu_Z\), and substitute \(zj\) for \(j\). This gives the integral of
\[
 L(z,j)=u(x^{-1}\iota(j))l(zj)=K(\iota(z)x,zj).
\]
The map \(z\mapsto\iota(z)x\) is a closed embedding on \(C\), so \(z\) is confined to a compact set by the first projection of the support of \(K\). Then \(zj\in\operatorname{tsupport}(l)\) bounds \(j\) in a compact set as well. Compact-support Fubini and the formula for the average of \(l\) identify this average of \(a\), multiplied by \(\delta^{-1}\), with the twisted orbital integrand by `TwistedFibers`.

Use the quotient integral formula for \(G\) and interchange the two integrals of \(K\). Inversion and right invariance give \(\int_G u(x^{-1}\iota(j))\,d\mu(x)=\int_G u\,d\mu\). This yields the claimed product.

For the vanishing assertion, suppose \(P(u,b)(x^{-1}y\theta(x))\ne0\). The support clause of `TwistedFibers` gives \(g\in G\) and \(m\in V\) with \(x^{-1}y\theta(x)=g\iota(m)\theta(g)^{-1}\). Thus \((xg)^{-1}\) witnesses twisted conjugacy of \(\iota(m)\) to \(y\). If the class misses \(\iota(V)\), the integrand therefore vanishes everywhere, for any choice of quotient measure.
