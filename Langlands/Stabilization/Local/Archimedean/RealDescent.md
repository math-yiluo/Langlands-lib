# The three real compact variants on the orbital quotient

`RealDescentStatement` gives the simultaneous factorization argument of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.5.14, printed pp. 1084–1085. The three conclusions are the quotient assertions of IX.5.9, IX.5.11 and IX.5.13 (2), pp. 1080–1084. The statement specifies the geometric, leading map and spectral inputs to the argument.

## Coordinates and weighted integrals

The finite partial order indexes the Levi spaces. Each `RealLevi` fixes its twisted real chart, source character, Haar measure, orbital data, height and translations. The test space consists of smooth compact tests with finite translates, with Haar line written in the frame of the source measure. Write $Q_G$ for the quotient by the common kernel of the regular source integrals and $V_M$ for the almost compact invariant quotient. The map $j_M:Q_M\to V_M$ is induced by compact inclusion.

For $M\le G$, `RealLeviPair` uses these two charts and a `LeviChart` with compatible characters. Its `ambient` uses the actual `RealJData`, the ambient character and measure, and the identity on compact tests. `RealLeviArray` requires a common orbital span $S_M$ on the Levi smooth compact tests containing the regular source forms and the unique pairing condition of [RealCompactIntegral](RealCompactIntegral.md). In the notation of that module the pairing sends
$$
 (D^{\tilde M}(p)^{1/2} O_t\otimes dm_t^*,\ f\otimes dg)
 \longmapsto J^G_M(p,dg,dh_t,f),
$$
where $O_t$ is the raw quotient form, $p=t.\mathrm{point}$ and the right side is `WeightedReal.weightedJ`. Existence and uniqueness on these generators is the first conclusion of `RealCompactIntegralStatement` under its regularity hypotheses. `RealLeviArray.J` evaluates this pairing on $\delta\otimes dm^*$ and $f\otimes dg$ with the two source measures, and extends by zero when $M\not\le G$.

## Leading identities and support

Write $\psi_M^G=\phi^{rat,G}_M$, $\phi_M^G$ for the ordinary leading map and $C.c\phi$ for the compact constant terms of IX.5.8. The statement takes linear maps with the following hypotheses.

* The rational row is zero off the upper interval, is $j_M$ after projection on the diagonal, and takes values with a representative of finite translates. IX.5.12 (2), p. 1082, is assumed in the form
  $$\phi_M^G(f)-\psi_M^G(f)=\sum_{L>M}\theta_M^{rat,L}(\psi_L^G(f)).$$
  All maps are in fixed measure coordinates, extended by zero for unrelated indices in the application.
* For a family of tests $x=(x_G)_G$ write $\Phi_L(x)=\sum_G\phi_L^G(x_G)$. `LeadingEvaluation` assumes the following consequence of the ordinary invariant recursion of V.1.3 and its cutoff interpretation. If $\Phi_L(x)=0$ for every $L>M$, then for any representative $f$ of $\Phi_M(x)$,
  $$\sum_G J_M^G(\delta,x_G)=\delta((b\circ H_M) f)$$
  for all $\delta\in S_M$ and all smooth compact cutoffs $b$ equal to one near every height of its support. In the ordinary expansion of $J$ the terms indexed by $L>M$ are linear evaluations of $\Phi_L(x)$ and thus vanish in this case. This hypothesis on the leading maps involves no compact subtraction. It supplies the ordinary evaluation step behind IX.5.13 (5) and IX.5.14 (4).
* For each $M,G,f$, the function $\delta\mapsto J_M^G(\delta,f)$ satisfies `HasRealOrbitalBound`. This is the support input used to obtain IX.5.13 (3). The support is the distributional support of the actual linear form on the Levi. The bound uses the saturation of a compact set by twisted conjugacy.

## Descent and spectral inputs

`ProperThetaDescent` from [TriangularDescent](TriangularDescent.md) is the proper constant term identity on p. 1085 and the orbital kernel property for its contributing tests. It uses $D_M^R$ for the constant term, $d_R^G(M,L)$ for the transverse coefficient and $g$ for the descended tests. For $R<M<G$ the sum is over $L<G$.

`EllipticHeights` from [LeviCancellation](LeviCancellation.md) imposes the chamber partition, the finite type hypotheses, the Fourier identity on the leading rational maps for deep contours, and inversion and shift independence on compact values. The normalization uses the positive Fourier phase $+2\pi i\langle X,t\rangle$. The separation hypothesis says that a compact image whose proper constant terms and all zero-shift elliptic heights vanish is zero. It includes the passage from height coefficients to characters in the last paragraph of IX.5.14.

## Conclusions

For either leading row $F=\psi_M,\phi_M$, the difference
$$
 F_G(f)-\sum_{L<G}\overline T_L(C.c\phi_L^G(f))
$$
equals $\overline T_G([f])$, where $\overline T$ is `C.compactTheta F`, computed using linear representatives. Thus each difference factors through the compact orbital quotient. For every $M,\delta\in S_M,G\ge M$, the very same quotient construction with leading row `Y.J M δ` gives on $[f]$ the compact integral `Y.compact` on $f$. This last integral is `realCompactIntegral` in the order restricted to $L\ge M$, exactly the subtraction of IX.5.13 (1).

The conclusions are linear factorizations. The construction of compatible Levi data, the ordinary leading identity, the geometric bounds and the analytic hypotheses listed above are outside these implications.
