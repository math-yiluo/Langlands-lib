# Ordinary orbital integrals under a change of auxiliary data

`RealAuxiliaryOrbitalChangeStatement` treats the ordinary orbital
generators in the first assertion of Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1, V.2.1 (1), printed p. 492.
The split into ordinary and transferred generators occurs on pp. 495–496.
This is a measured version of the ordinary case, with hypotheses on
descent and comparison of the neutral quotient measures.

## Projection

Use a real auxiliary system \(Y\) with upstairs group \(J\), twist
\(\varphi\) and character \(\lambda_Y=Y.S.\chi\). The compact invariant
quotient uses `auxiliarySource Y.S`, hence the upstairs regular measures
and trivial orbital character. A datum \(t\) consists of a point \(p\),
an ambient Haar measure and a measure on the left quotient by
\(N_p=J_p^\circ(\mathbb R)\) compatible with the ambient measure and a
Haar measure on \(N_p\). The point can be singular. For a smooth test
\(g\) transforming by \(\lambda_Y^{-1}\) and compactly supported modulo
the auxiliary centre, `realAuxiliaryOrbit Y C t` is the function
\[
   U_t(g)=\int_{N_p\backslash J(\mathbb R)}
          g(x^{-1}p\varphi(x))\,d\nu_t(x).
\]
The normalization is that of `realOrbitForm` in Haar coordinates,
without a discriminant factor. The determinants in the regular tests
defining the quotient stay in those tests.

Assume absolute convergence of all compact orbital forms and that each
annihilates the common kernel of regular orbital integrals on compact
tests. Write \(B\) for the upstairs auxiliary invariant quotient and
\(b\) for projection onto \(B\). For a continuous linear form \(\rho\)
on \(B\), the first conclusion is
\[
 \rho\in\texttt{realAuxiliaryImage}(D_{\rm orb})
 \quad\Longleftrightarrow\quad
 \rho\circ b\in\operatorname{span}_{\mathbb C}\{U_t\}_t.
\]
The span on the right is taken in the space of all functions of \(g\).
The Endoscopy premises `Transfer.Archimedean.OrbitalStatement` and
`Transfer.Archimedean.CentralAverageStatement` supply the regular
integral and central averaging results. The central Haar measure is
arbitrary. Averaging uses \(\lambda_Y\) as in II.1.10 (4), p. 214.
The image itself uses germs. A compact representative agreeing with
\(g\) near the orbit gives the very same integrand there. Together
with compact descent, this identifies the projected generators.

## Comparison

Take a second such system \(Z\) with its own central Haar measure and
compact descent and convergence hypotheses. The map on tests is
`A.tests` for a `Glue` from \(Y\) to \(Z\). At points above corresponding
base points it multiplies by \(w\), the inverse of the function in
V.1.4, p. 479, before (5). `RealNeutralLink` pairs \(t\) with a datum
\(s\) on \(Z\) by a measure-preserving measurable equivalence of the two
neutral quotients. For each representative \(x\) there is a representative
of its image for which the conjugates project to corresponding base
points and \(w\) on that pair is a fixed unit \(a\).

Assume every datum on either side admits such a partner. For forms
\(\rho,\sigma\) satisfying
\(\rho(b(g))=\sigma(b_Z(A g))\) for all \(g\), membership in the two
projected orbital spaces is equivalent. Indeed the link gives
\(U_s(A g)=aU_t(g)\), and the unit disappears upon taking spans.
Construction of the measured links and comparison of the transferred
generators are separate from this assertion.
