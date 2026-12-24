# The partial normalization of intertwining operators

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.5.1,
printed pp. 1062–1065 (source `moeglin-waldspurger-2016-twisted-stabilization-2`).

## The source

Let \(M\) be a Levi subgroup of \(G\) over \(\mathbb R\) and \(\pi\) an irreducible tempered
representation of \(M(\mathbb R)\). For \(P,P'\in\mathcal P(M)\) and \(\lambda\in\mathcal A^*_{M,\mathbb C}\)
the intertwining operator \(J_{P'|P}(\pi_\lambda)\) is meromorphic in \(\lambda\), and Arthur's
normalized operator is \(R_{P'|P}(\pi_\lambda)=r_{P'|P}(\pi_\lambda)^{-1}J_{P'|P}(\pi_\lambda)\) for a
meromorphic scalar function \(r_{P'|P}(\pi_\lambda)\).

Let \(\pi\) first be a discrete series representation and \(T\) an elliptic maximal torus of \(M\).
Write \(A_M\) for the identity component, in the real topology, of the real points of the split
centre of \(M\), and assume the central character \(\omega_\pi\) of \(\pi\) trivial on \(A_M\). Then
the infinitesimal character \(\mu(\pi)\) is the \(W_M\)-orbit of an element of
\(\mathfrak h^M_{\mathbb R}=(X_*(T)\otimes\mathbb R)^-\), and MW fix such an element, also written
\(\mu(\pi)\). The set \(\Sigma_{P'|P}(T)\) consists of the roots of \(T\) in the unipotent radical of
\(P\) and not in that of \(P'\); the non-trivial element \(\sigma\) of \(\mathrm{Gal}(\mathbb C/\mathbb R)\)
acts on it. Following Arthur, MW write \(r_{P'|P}(\pi_\lambda)\) as a product over
\(\Sigma_{P'|P}(T)\):

* for each orbit \(\{\alpha,\sigma(\alpha)\}\) of two complex roots, MW choose the member \(\alpha\)
  with \(\langle\mu(\pi),\sigma(\check\alpha)-\check\alpha\rangle\le0\) (interchanging \(\alpha\) and
  \(\sigma(\alpha)\) if necessary) and take the factor
  \(r_{(\alpha)}(\pi_\lambda)=2\pi\langle\mu(\pi)+\lambda,\check\alpha\rangle^{-1}\). Since \(\lambda\) is
  \(\sigma\)-invariant, \(\langle\lambda,\check\alpha\rangle=\langle\lambda,\sigma(\check\alpha)\rangle\), but the
  pairings with \(\mu(\pi)\) can differ, so this choice changes the factor; when
  \(\langle\mu(\pi),\sigma(\check\alpha)-\check\alpha\rangle=0\) both members give the same factor;
* for each real root \(\alpha\) (then \(\langle\mu(\pi),\check\alpha\rangle=0\)), the factor
  \(r_\alpha(\pi_\lambda)=\Gamma_{\mathbb R}(\langle\lambda,\check\alpha\rangle+N_\alpha)
  \Gamma_{\mathbb R}(\langle\lambda,\check\alpha\rangle+N_\alpha+1)^{-1}\), where
  \(\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)\) and \(N_\alpha\in\{0,1\}\) depends on \(\pi\) and
  \(\alpha\).

MW put \(\Gamma_0(s)=\Gamma_{\mathbb R}(s)\Gamma_{\mathbb R}(s+1)^{-1}\). From
\(\Gamma(s+1)=s\Gamma(s)\) they get \(\Gamma_0(s+1)=\frac{2\pi}{s}\Gamma_0(s)^{-1}\). For a real root
\(\alpha\) they put \(\epsilon(\alpha)=(-1)^{N_\alpha}\) and
\(\rho_\alpha(\pi_\lambda)=\Gamma_0(\langle\lambda,\check\alpha\rangle)^{\epsilon(\alpha)}\), so that
\[
r_\alpha(\pi_\lambda)=\rho_\alpha(\pi_\lambda)\Big(\frac{2\pi}{\langle\lambda,\check\alpha\rangle}\Big)^{N_\alpha}.
\]
The function \(\rho_{P'|P}(\pi_\lambda)\) is the product of the \(\rho_\alpha(\pi_\lambda)\) over the
real roots in \(\Sigma_{P'|P}(T)\). The quotient
\(r^{rat}_{P'|P}(\pi_\lambda)=\rho_{P'|P}(\pi_\lambda)^{-1}r_{P'|P}(\pi_\lambda)\) is a rational function of
\(\lambda\), while \(\rho_{P'|P}(\pi_\lambda)\) may have infinitely many polar hyperplanes. The partially
normalized operator is
\[
R^{rat}_{P'|P}(\pi_\lambda)=\rho_{P'|P}(\pi_\lambda)^{-1}J_{P'|P}(\pi_\lambda)
=r^{rat}_{P'|P}(\pi_\lambda)R_{P'|P}(\pi_\lambda).
\]
For a general irreducible tempered \(\pi\), MW fix a Levi subgroup \(R\) of \(M\) containing
\(M_0\), a parabolic subgroup \(S\in\mathcal P^M(R)\), an irreducible discrete series representation
\(\sigma\) of \(R(\mathbb R)\) whose central character \(\omega_\sigma\) is trivial on \(A_R\) (the identity
component of the real points of the split centre of \(R\)), and \(\lambda_0\in i\mathcal A^*_R\), such
that \(\pi\) is a subrepresentation of \(\mathrm{Ind}^M_S(\sigma_{\lambda_0})\); the unitary twist on
\(A_R\) is thus carried by \(\lambda_0\). They put
\(\rho_{P'|P}(\pi_\lambda)=\rho_{Q'|Q}(\sigma_{\lambda_0+\lambda})\) and
\(r^{rat}_{P'|P}(\pi_\lambda)=r^{rat}_{Q'|Q}(\sigma_{\lambda_0+\lambda})\), with \(Q,Q'\in\mathcal P(R)\)
determined by \(Q\subset P\), \(Q'\subset P'\) and \(Q\cap M=Q'\cap M=S\), the right sides being the
discrete series definitions above for \(\sigma\), an elliptic maximal torus of \(R\) and
\(\Sigma_{Q'|Q}\). (As MW do, the letter \(\sigma\) denotes both this representation and the Galois
element; in \(\langle\mu(\sigma),\sigma(\check\alpha)-\check\alpha\rangle\) the second one is the Galois
element.)

MW also state that the matrix coefficients of \(R^{rat}_{P'|P}(\pi_\lambda)\) between \(K\)-finite
vectors are rational in \(\lambda\). That statement concerns the operators themselves and is not
in this file.

## The module

`Gammaℝ` is Mathlib's `Complex.Gammaℝ`, which is \(\Gamma_{\mathbb R}\). Mathlib gives
`Complex.Gamma` the value `0` at its poles, and inversion and division by `0` give `0`. The four
statements below are pointwise identities between these totalized values. At points where every
gamma value involved is finite and nonzero and no denominator vanishes, the totalized values are
the values of MW's meromorphic functions, and the identities are MW's identities there. The
hypotheses of the statements do not exclude every pole: statements 1 and 2 allow \(s=-1\),
statement 3 allows a complex value \(\langle\mu(\pi)+\lambda,\check\alpha\rangle=0\), and statement 4
allows \(\rho_{P'|P}(\pi_\lambda)^{-1}\) to have a pole (for one real root with \(N_\alpha=1\) at
\(\langle\lambda,\check\alpha\rangle=0\), \(r_{P'|P}=\pi\ne0\) while \(\rho_{P'|P}\) has the Lean value `0`).
At such points the identities hold for the totalized values only.

* `gammaZero s` is \(\Gamma_0(s)\). `realRootFactor N s` is
  \(\Gamma_{\mathbb R}(s+N)\Gamma_{\mathbb R}(s+N+1)^{-1}\), the factor \(r_\alpha\) at
  \(s=\langle\lambda,\check\alpha\rangle\). `realRootRho N s` is \(\Gamma_0(s)^{(-1)^N}\), the factor
  \(\rho_\alpha\). `complexRootFactor t` is \(2\pi t^{-1}\), the factor \(r_{(\alpha)}\) at
  \(t=\langle\mu(\pi)+\lambda,\check\alpha\rangle\) for the member \(\alpha\) of the orbit chosen above.
* A `NormalizationData V` records the roots of \(\Sigma_{P'|P}(T)\) that enter
  \(r_{P'|P}(\pi_\lambda)\), for \(\lambda\) in a complex vector space `V` standing for
  \(\mathcal A^*_{M,\mathbb C}\):
  - a finite type `RealRoot` of real roots, each with an affine function
    `realValue α l = realShift α + realCoroot α l` and an integer `N α ≤ 1`;
  - a finite type `ComplexOrbit` of orbits of two complex roots, each with an affine function
    `complexValue β l = complexShift β + complexCoroot β l`.

  The data carry no Galois action and no rule for choosing a member of an orbit: to realize MW's
  factor, `complexShift β` and `complexCoroot β` must be those of the member \(\check\beta\) of the
  orbit chosen by \(\langle\mu(\pi),\sigma(\check\beta)-\check\beta\rangle\le0\). For a discrete series
  \(\pi\) with \(\omega_\pi\) trivial on \(A_M\), `realValue α λ` is \(\langle\lambda,\check\alpha\rangle\) and
  `complexValue β λ` is \(\langle\mu(\pi)+\lambda,\check\beta\rangle\) for this chosen \(\check\beta\). For
  the general tempered case, with \(\sigma\), \(R\), \(\lambda_0\), \(Q\), \(Q'\) as above, the roots are
  those of an elliptic maximal torus of \(R\) in \(\Sigma_{Q'|Q}\), the member of each complex orbit is
  chosen by \(\langle\mu(\sigma),\sigma(\check\beta)-\check\beta\rangle\le0\), and the shifts also contain
  \(\lambda_0\): the values are \(\langle\lambda_0+\lambda,\check\alpha\rangle\) and
  \(\langle\mu(\sigma)+\lambda_0+\lambda,\check\beta\rangle\), with \(\lambda\in\mathcal A^*_{M,\mathbb C}\subset\mathcal A^*_{R,\mathbb C}\).
* `factor l` is \(r_{P'|P}(\pi_\lambda)\), `rho l` is \(\rho_{P'|P}(\pi_\lambda)\) and
  `rationalFactor l` is \(r^{rat}_{P'|P}(\pi_\lambda)=\rho_{P'|P}(\pi_\lambda)^{-1}r_{P'|P}(\pi_\lambda)\).
* For a family `J : V → W` with values in a complex vector space `W` (standing for the operators
  \(J_{P'|P}(\pi_\lambda)\)), `normalization J l` is \(r_{P'|P}(\pi_\lambda)^{-1}J(\lambda)\) and
  `partialNormalization J l` is \(\rho_{P'|P}(\pi_\lambda)^{-1}J(\lambda)\).

`RationalNormalizationStatement` is the conjunction of four statements:

1. \(\Gamma_0(s+1)=\frac{2\pi}{s}\Gamma_0(s)^{-1}\) for \(s\ne0\).
2. `realRootFactor N s = realRootRho N s * (2π/s)^N` for `N ≤ 1` and \(s\ne0\), the identity
   \(r_\alpha=\rho_\alpha(2\pi/\langle\lambda,\check\alpha\rangle)^{N_\alpha}\).
3. If no `realValue α l` is a nonpositive integer, then
   \[
   r^{rat}_{P'|P}(\pi_\lambda)=\prod_\beta\frac{2\pi}{\langle\mu(\pi)+\lambda,\check\beta\rangle}
   \prod_\alpha\Big(\frac{2\pi}{\langle\lambda,\check\alpha\rangle}\Big)^{N_\alpha}.
   \]
   The right side is a rational function of \(\lambda\) (with the totalized value `0` where a
   denominator vanishes), which is MW's assertion that \(r^{rat}_{P'|P}(\pi_\lambda)\) is rational. At
   the excluded points \(\Gamma_0\) has a zero or a pole, so \(\rho_\alpha\) does too. In the tempered
   case the values are the shifted ones \(\langle\lambda_0+\lambda,\check\alpha\rangle\) and
   \(\langle\mu(\sigma)+\lambda_0+\lambda,\check\beta\rangle\) described above.
4. If \(r_{P'|P}(\pi_\lambda)\ne0\), then
   `partialNormalization J l = rationalFactor l • normalization J l`, which is
   \(R^{rat}_{P'|P}(\pi_\lambda)=r^{rat}_{P'|P}(\pi_\lambda)R_{P'|P}(\pi_\lambda)\).

## Scope

The file does not define the intertwining operators \(J_{P'|P}(\pi_\lambda)\), the representations
\(\pi_\lambda\), the integers \(N_\alpha\) or the parameter \(\mu(\pi)\). It does not prove Arthur's
product formula for \(r_{P'|P}(\pi_\lambda)\). The roots and their integers are data of a
`NormalizationData`, and `J` is an arbitrary family. The file does not treat the rationality of the
matrix coefficients of \(R^{rat}_{P'|P}(\pi_\lambda)\) or the rational weighted characters of
IX.5.2. It states the four identities and does not prove them.
