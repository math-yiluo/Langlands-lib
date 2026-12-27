# Full-group twisted kernel and the zero Levi test

`FullLeviKernelStatement` gives the compact kernel in one Levi term of the
descent calculation of Mœglin and Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. I, V.1.2, p. 471, first display. This derived step
combines the split averaging in `SplitAverageTraceStatement` at the level of
operators with `TwistedLeviKernelStatement` and `AveragedLeviTestStatement`.
Identification with the normalized twisted constant term still requires a
comparison of the measures and modulus on the full Levi. Identification of
the face weight is separate as well.

Let \(R\) be a real reductive group of inner type on \(G\), with parabolic
pair \(P\), unitary Hilbert representation \(\sigma\) of its zero Levi
subgroup and arbitrary complex exponent \(\nu\). Use a topological twisted
space \(B\) with point \(\delta\), a continuous unitary character \(\psi\)
of \(G\) and a complex linear isometric automorphism \(U\) on the coefficient
space satisfying `CompatibleInductionTwist`. Thus the point preserves the
maximal compact subgroup \(K\) and inducing subgroup, and \(U\) intertwines
the normalized inducing action. Write \(\pi\) for normalized induction.

Choose Borel structures as in the statement. Use Haar measures \(dm,da,dn\)
on `P.zeroLevi.zeroGroup`, `P.splitPartSlice` and the nilradical, respectively,
\(d\mu,dz,dg\) on \({}^0G,A_G,G\) and probability Haar \(dk\) on \(K\).
There is a twisted action on \(\pi\) with isometry \(\tau\) at \(\delta\)
and a compact group automorphism \(\theta=\operatorname{Ad}(\delta)|_K\).
There are positive constants \(c,r\) such that \(d\mu\) is \(c\) times the
pushforward under `P.inducingSliceCompactMul` of the Levi slice product for
\(dm,da\) times \(dn\) times \(dk\), and \(dg\) is \(r\) times the pushforward
of \(d\mu\,dz\) under multiplication. A continuous character \(\chi\) on
\(A_G\) satisfies \(\chi(\exp H)^{-1}=\exp(\nu(iH))\) for the central split
inclusion \(i\).

For every smooth compactly supported test \(f\) in the chart \(g\mapsto g\delta\),
put
\[
 F(h)=r\int_{A_G} f(zh)\chi(z)^{-1}\,dz,\qquad h\in{}^0G.
\]
This is continuous with compact support. The integrated operator \(I(f)\)
for \(\pi,dg\) is the integrated action of \(F\) on the slice with \(d\mu\).
For \(m\) in the zero Levi subgroup define
\[
 g_f(m)=\int_{K\times A_{P,0}\times N_P} \psi(k)c\,
 F(k^{-1}m\exp(H)n\theta(k))\exp(\nu(H)+\rho(H))\,d(k,a,n),
\]
where \(A_{P,0}\) is `P.splitPartSlice`, \(H\) its additive coordinate and
the measure is the product of \(dk,da,dn\). This function belongs to
`TestFunction P.zeroLevi` for every split character of that zero Levi.

Writing \(D_F\) for `P.inducedLeviKernel` formed with \(dm,da,dn,\sigma,\nu\),
the norm-continuous kernel
\[
 A(k,l)=\psi(l)^{-1}c D_F(k,\theta(l))\circ U
\]
represents the extension of \(I(f)\tau\) by zero to the ambient compact
picture \(L^2(K,\mathcal H_\sigma)\). For every coefficient vector \(x\),
with \(j=\) `P.zeroLeviZeroGroupEquiv`,
\[
 \int_K A(k,k)x\,dk = \int g_f(jm)\,\sigma(jm) Ux\,dm.
\]
The inverse on the character in the kernel is removed by inversion of the
compact variable in the diagonal integral.
