# Kottwitz's Lefschetz formula for regular support on the Harris CM tower

The module contains two propositions in
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame`.
`CMHarrisKottwitzRegularSupportLefschetzGeometricSideStatement` gives the
geometric side of the trace formula for the Lefschetz number of a Hecke
correspondence composed with geometric Frobenius. The statement restricts
`CMHarrisKottwitzLefschetzGeometricSideStatement` to Hecke elements with regular
support and uses regular stable orbital formulas. The second proposition,
`CMHarrisKottwitzRegularSupportLefschetzAutomorphicTraceStatement`, relates
the same Lefschetz number to the alternating trace on \(K_U\)-fixed
automorphic cohomology. It uses the real trace data of
`CMHarrisKottwitzSpectralSideStatement`. [Geometric and spectral side statements](HarrisTaylorCMKottwitzTraceSides.md)

## Common hypotheses

- The Harris data give the rational similitude group \(G\), the signature
  charts \(C\), and the ordinary level \(K_U=(\operatorname{inverseOpposite}
  U.\mathrm{obj}).\mathrm{subgroup}\) of the small level \(U\).
  The inherited representability and sheaf hypotheses supply the
  \(\lambda\)-adic tower and its Hecke and Galois actions.
  [Right-frame tower and trace conventions](HarrisTaylorCMKottwitzMatchedHeckeTrace.md)
- The division hypothesis on \(A\) provides the compact setting for the
  point count and the trace formula, with \(G/A_G\) anisotropic over
  \(\mathbb Q\). The rank and signature hypothesis \(3\le n\) or the
  existence of a second real place ensures positivity of real
  similitude multipliers. Absolute irreducibility of \(\rho\) puts
  the coefficients in the setting of Kottwitz's real packet formulas.
  [Real multiplier positivity](../../Unitary/HarrisRealMultiplierPositive.md)
- The prime \(q_0\), its chart \(c_q\), and a place \(w\mid q_0\) of the
  CM field \(F\) are specified before the finite set \(s\) and its
  coefficients \(c\) in \(K\). They specify where to test regularity of
  \(h=\sum_{g\in s}c(g)[K_U g K_U]\).
  `HasRegularSupportAt D U q₀ cq w s c` means that every point of each
  double coset with \(c(g)\ne 0\) has a separable matrix characteristic
  polynomial at \(w\). [Regular support at one place](HarrisTaylorCMKottwitzRegularSupport.md)
- After fixing this support data there is a finite exceptional set \(S\).
  For each prime \(p_0\) outside \(S\) unramified in \(F\), the chart \(c'\)
  supplies its level \(L_p\), and `hsplit` identifies \(K_U\) with
  \(L_p\times K^{p_0}\). This is the product level at which the finite
  spherical function is inserted. The embedding
  \(\theta:\mathbb C\to\overline{\mathbb Q}_{p_0}\), applied to the
  distinguished CM embedding of \(F\), selects \(v_\theta\mid p_0\)
  on the generic tower. The normalized reflex scalar map includes
  CM conjugation. The count trait therefore uses
  \(\theta_c=\theta\circ\mathrm{conj}\), written
  `θ.comp (starRingEnd ℂ)`. The theorem `harrisPlace_conjugatedBase`
  transports the place selected by \(\theta_c\) on the count trait
  to \(v_\theta\).
  [Reflex scalar map](../HarrisKottwitzGenericFibre.md)
  [Conjugated place transport](../HarrisKottwitzPointCountGeometry.md)
- The positive integer \(j\) gives the power of geometric Frobenius
  at \(v_\theta\). Under the rank and signature hypothesis the local
  reflex degree equals the inertia degree of the count place, by
  `localDegree_eq_inertiaDegree_harrisCM`. This place and \(v_\theta\)
  have the same residue degree \(f_{v_\theta}\), so the test datum \(T\)
  at \(\theta_c\) uses the exponent \(j\) and an unramified extension
  of degree \(f_{v_\theta}j\). The spherical base change \(B\) for this
  count datum gives \(f_j=B.\mathrm{fj}\).
  `KottwitzLocal.RegularStableOrbitalMatchingIdentity B` matches its
  stable orbital integrals with the signed twisted orbital integrals
  of the count test at regular semisimple elements, with vanishing
  off norms.
  [Frobenius and the local test](../../../../notes/harris/kottwitz-count-target-test-comparison.md)
- The coefficient place \(\lambda\) of \(K\) lies above
  \(\ell\ne p_0\). The derived-category instances give the sheaf
  cohomology and its coefficient modules. The embedding
  \(\iota:K_\lambda\to\mathbb C\) makes \(\mathbb C\) a \(K\)-algebra,
  gives the complex coefficients \(\xi=\mathbb C\otimes_K W\), and
  carries the alternating Lefschetz number from \(K_\lambda\) to
  \(\mathbb C\).
- The character \(\chi\) of \(Z(\mathbb R)\) is the central character
  of \(\xi\). The nonempty family \(f_{\mathrm{Inf}}\) consists of
  tests that transform by \(\chi\) under positive real scalars and
  have compact support on \(G_1=\{g\in G(\mathbb R):|\nu(g)|=1\}\).
  Its pointwise average \(f_\infty\) has
  `KottwitzReal.HasRegularStableOrbitalValues` for the supplied Haar
  measure \(\mu_1\) on \(G_1\). These are the values of Lemma 3.1 on
  regular semisimple classes. The value is zero off elliptic classes
  and is the compact-form sign times \(\operatorname{tr}\xi(\gamma)\)
  divided by the compact centralizer volume on elliptic classes.
  [Regular stable orbital values](../HarrisPseudoCoefficientStableOrbitalReduction.md)

## Why the contributing rational classes are regular

One can include \(q_0\) and the primes where \(h\) fails to factor as
\(h^{p_0}\otimes 1_{L_p}\) in \(S\). A nonzero summand in (5.1) has
a nonzero orbital integral of \(h^{p_0}\) on the prime-to-\(p_0\)
class of \(\gamma\). The class therefore meets the support of
\(h^{p_0}\), and its \(q_0\)-component is conjugate into the projection
of the support of \(h\) at \(q_0\). That support lies in the union of
the double cosets with nonzero coefficient. The local component is
stably conjugate to the image of the rational representative
\(\gamma_0\), so their matrix characteristic polynomials in the
chart at \(w\) agree. This polynomial is the scalar extension of the
reduced characteristic polynomial of \(\gamma_0\) over \(F\).
Separability over \(F_w\) implies separability over \(F\) and hence
regular semisimplicity at \(p_0\) and at infinity.

The same support argument applies to the geometric sum since the
finite test factors as \(h^{p_0}\otimes f_j\) at the primes under
consideration. The contributing centralizers are tori, whose inner
forms are identified with the tori themselves. Thus the comparison
uses the regular part of Lemma 3.1 and the regular local matching.
[Kottwitz, (5.1)–(5.2), printed pp. 661–663](https://www.cmat.edu.uy/~lessa/rotation/bibliography/Inventiones_Mathematicae-Vol_108.pdf#page=647)

## The geometric side

Write \(L\) for the alternating Lefschetz number
\(\sum_{i=0}^{2(n-1)}(-1)^i\operatorname{tr}(h_\lambda\circ\Phi_v^j\mid
N^i_\lambda)\), where \(N^i_\lambda\) is degree-\(i\) tower
cohomology fixed by \(K_U\). In Lean the summands use
`cmHarrisTowerFixedHeckeGaloisTrace`. The proposition gives a product
Haar measure \(\mu_H\) on \(G_1\times G(\mathbb A_f)\) extending
\(\mu_1\) with finite factor giving \(K_U\) volume one. It also gives
geometric-side data \(\Gamma\) for \(f_\infty\otimes\phi\), where
\(\phi=h*(f_j\otimes 1_{K^{p_0}})\) with coefficients sent to
\(\mathbb C\) by \(\iota\), such that

\[
\iota(L)=|\ker^1(\mathbb Q,G)|\,\Gamma.\mathrm{value}.
\]

The local factors in (5.1) come from the count for a single copy of
the canonical Shimura variety. The lattice calculation in the 1992
JAMS paper, §16, printed pp. 430–433, gives the hyperspecial double
coset from the determinant condition. The canonical-model correction
on p. 442 assigns the count to \((G,h^{-1})\) in Kottwitz's notation.
In ordinary group coordinates the count test is the characteristic
function for \(T\) at \(\theta_c\). Its spherical base change gives
the \(f_j\) in (5.2). The regular local matching and real orbital
values give that stable sum, which Lemma 4.1 identifies with the
geometric side of (4.1). The factor
\(|\ker^1(\mathbb Q,G)|\) comes from the copies of the canonical variety
in the PEL moduli space.
[Kottwitz, printed p. 400, §16 and (19.5)–(19.6)](https://doi.org/10.1090/S0894-0347-1992-1124982-1)
[Count test in ordinary group coordinates](../../../../notes/harris/kottwitz-count-target-test-comparison.md#transport-of-the-count-to-ordinary-coordinates)

## The automorphic cohomology trace

The second statement also takes \(N>0\) and assumes that \(f_\infty\)
has trace \(\operatorname{ep}(P\otimes\xi)/N\) on each real irreducible
admissible \(P\) of central character \(\chi^{-1}\). Here
\(\operatorname{ep}\) is the alternating dimension of relative Lie
algebra cohomology. In Lemma 3.2, \(N\) is the size of the real
discrete-series packet times \(\lvert\pi_0(G(\mathbb R)/Z(\mathbb R))\rvert\).
The conclusion is

\[
N\,\iota(L)
=|\ker^1(\mathbb Q,G)|\sum_{i=0}^{2(n-1)}(-1)^i
\operatorname{tr}\bigl(h\circ f_j\mid H^i_{\mathrm{aut}}(K_U,\xi)\bigr).
\]

Here \(H^i_{\mathrm{aut}}(K_U,\xi)\) is the \(K_U\)-fixed part of the
direct sum of relative Lie algebra cohomology of automorphic forms,
indexed by the characters of the positive real scalars.
The operator in Lean is `quotientDirectSumHeckeLocalOperator` on
the family `D.automorphicCharacterCohomologyAction`.

The passage from (5.2) to (5.3) uses (4.1) and Lemma 4.1 with the
same \(f_j\) from the count datum at \(\theta_c\). On the automorphic
side, averaging over \(Z(\mathbb R)\cap G_1\) with the
weight \(\chi^{-1}\) implements covariance under the full real
centre. Central translation preserves regular semisimplicity.
The averaging preserves the regular stable orbital values and the
traces in the inverse central character. Lemma 3.2 then gives the
relative Lie algebra cohomology weights in the spectral sum, as in
`CMHarrisKottwitzAutomorphicCohomologyTraceStatement`. Thus that
alternating trace for one copy is \(N\) times the geometric value,
and comparing with \(\iota(L)\) gives the displayed scaling. The
comparison passes directly through the trace formula to
automorphic cohomology. [One-copy automorphic trace](HarrisTaylorCMKottwitzCohomologyTrace.md)
[Compact central averaging](HarrisTaylorCMKottwitzCentreStableAverage.md)

## Sources

- R. E. Kottwitz, *On the \(\lambda\)-adic representations associated to
  some simple Shimura varieties*, Invent. Math. **108** (1992), 653–665.
  Printed pp. 654–656 give the group, coefficients, automorphic
  cohomology weights and good-prime conditions. Lemma 2 is on p. 658,
  Lemmas 3.1–3.2 on p. 659, (4.1) and Lemma 4.1 on p. 660,
  (5.1) on pp. 661–662, and (5.2)–(5.3) on p. 663.
  Retained source `kottwitz-1992-lambda-adic-simple-shimura`, SHA-256
  `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
  [Published volume, article starting on printed p. 653](https://www.cmat.edu.uy/~lessa/rotation/bibliography/Inventiones_Mathematicae-Vol_108.pdf#page=639)
- R. E. Kottwitz, *Points on some Shimura varieties over finite
  fields*, J. Amer. Math. Soc. **5** (1992), 373–444. Printed p. 400
  gives the copies of the canonical model. Section 16 on printed
  pp. 430–433 specifies the local lattice test. Equations (19.5)–(19.6)
  on printed p. 442 give the moduli-space and single-copy counts and
  specify the canonical Shimura datum using the inverse homomorphism.
  Retained source `kottwitz-1992-points-shimura-finite-fields`, SHA-256
  `c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`.
  [Published article](https://doi.org/10.1090/S0894-0347-1992-1124982-1)
