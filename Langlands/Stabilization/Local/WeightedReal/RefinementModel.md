# A compact model for descent through a refinement

`RefinementModelStatement` supplies `HasFaceModel` of `SmoothDescent`
for a face represented by induction in stages, given fibre identities and
a weighted trace on explicit Levi tests. This is a derived reduction for
the first display on p. 471 of Mœglin and Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. I, V.1.2. It treats one term before
multiplication by its descent coefficient.

Let \(G\) be a real reductive group of inner type, \(P\) a parabolic
pair and \(Q\) a parabolic pair in its zero Levi. With a Hilbert
representation \(\sigma\) of the zero Levi subgroup of \(Q\), form
\(\tau=I_Q(\sigma,\nu_Q)\), assumed unitary on a separable space \(Z\).
Use the outer parameter \(\nu\) and let \(\pi\) denote the direct normalized
induction on the refinement with transported coefficient and combined
parameter as in `RefinementTwist`. Let \(j\) be the canonical refinement
isometry followed by the inclusion of the iterated induction space into
\(L^2(K,Z)\), for the maximal compact subgroup \(K\).

Take a topological twisted space with point \(\delta\) and continuous
unitary character \(\psi\). Assume \(\operatorname{Ad}(\delta)\) restricts
to the indicated automorphism of the zero Levi subgroup of \(P\). Let
\(b\) be a twisted action on \(\pi\), and \(V\) a complex linear isometric
automorphism of \(Z\) satisfying `CompatibleInductionTwist` for \(P\).
Assume that \(b(\delta)\) and \(V\) satisfy `TransformsSections` on the
refinement and on \(Q\), respectively, with a common bounded coefficient
operator on the space of \(\sigma\) and the respective characters
\(\psi\) and its restriction.

Use the Borel structures and Haar measures of `FullLeviKernel`. For
probability Haar \(dk\) on \(K\) there are a compact automorphism
\(\theta=\operatorname{Ad}(\delta)|_K\) and positive scalars \(c,r\) such
that the slice Haar measure \(d\mu\) is \(c\) times the pushforward by
`inducingSliceCompactMul` of the Levi slice product for \(dm,da\) times
\(dn\,dk\), and \(dg\) is \(r\) times the product of \(d\mu\) and \(dz\)
pushed forward by multiplication. There is a continuous character
\(\chi\) of \(A_G\) satisfying \(\chi(\exp H)^{-1}=\exp(\nu(iH))\) for
the central split inclusion \(i\). For all compact smooth tests in the
chart \(g\mapsto g\delta\) one obtains \(F_f\in C_c({}^0G)\) and the
following test on the zero Levi subgroup of \(P\),
\[
 F_f(h)=r\int_{A_G} f(zh)\chi(z)^{-1}\,dz,\qquad
 g_f(m)=\int_{K\times A_{P,0}\times N_P}
  \psi(k)c\, F_f(k^{-1}m\exp(H)n\theta(k))
  \exp(\nu(H)+\rho(H))\,d(k,a,n).
\]
Here \(H\) is the additive coordinate of the split slice element \(a\).
The function \(g_f\) belongs to `TestFunction P.zeroLevi` for every split
character of that group.

Let \(f_y\) be any family of such compact smooth ambient tests. On a
submodule of the direct induction space take endomorphisms \(p_i\) with
bounded operators \(M_i\) on their ranges. Suppose a closed weight
\(W:D\subset Z\to Z\) satisfies `ActsFibrewise` via \(j\) for every
\(M_i\). Suppose also that for every \(y\) the operator
\[
 x\longmapsto \int g_{f_y}(m)\tau(m)Vx\,dm
\]
takes values in \(D\) and its composite with \(W\) is trace class with
trace \(J(y)\). In this integral the variable of `P.zeroLevi.zeroGroup`
is transported by `zeroLeviZeroGroupEquiv` in the test. Then the
operators \(\pi(f_y)b(\delta)\) and the values \(J(y)\) satisfy
`HasFaceModel` with these blocks. In particular the model requires a
continuous kernel for the unweighted action and a weight on its integrated
diagonal. It does not require values of the weight at individual kernel
entries. Identifying the face operators from the intertwining families,
computing their Levi traces and proving continuity of the resulting
functional remain hypotheses or separate steps in descent.
