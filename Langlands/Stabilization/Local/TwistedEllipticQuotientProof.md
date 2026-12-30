# Height coefficients on the quotient by induced forms

`twistedEllipticQuotient` proves
[TwistedEllipticQuotientStatement](TwistedEllipticQuotient.md). It
combines the cuspidality argument and the two spectral conclusions of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.4.4, pp. 977–978, for the given measured pair and the
spectral subspaces in the statement.

## Linear descent

Let \(P_a\) be the compact component at height \(a\). On the dual of the
compact orbital quotient consider the linear map
\[
  E(\chi)(f)(a)=\chi(P_a\epsilon(f)).
\]
A generator of \(Z=\texttt{inducedForms}\) has the form \(\tau\circ c\),
where the lower Levi embedding is not an isomorphism and carries the
specified descent data. The inducing form \(\tau\) can be arbitrary.
Indeed, [componentwise cuspidality](TwistedCuspidalProof.md) gives
\(c(P_a\epsilon(f))=0\) as a compact class. Hence \(E(\tau\circ c)=0\).
Induction on the span proves \(Z\subseteq\ker E\). The lemma
`descend_coefficients` uses `Submodule.liftQ` to obtain the linear
map \(Q\) on the quotient with \(Q([\chi])=E(\chi)\). Surjectivity of
`mkQ` determines \(Q\) uniquely. This step uses no spectral estimates.

## Estimates on the common subspace

Choose the linear lift \(u\) to almost compact tests from
[the measured defect construction](TwistedMeasuredDefectProof.md)
before fixing the spectral parameters. Each \(u(f)\) is bi-invariant under
a compact open subgroup that may depend on \(f\). Fix \(f\), the character
tower and the lattice coordinates in the statement.

* Let \(U\) be the span of the bottom traces composed with \(k\). For each
  generating trace, use `Epsilon.heightChange` for the bottom chart.
  The two component identities and compatibility of \(k\) identify its
  coefficient at each lattice point with the bottom trace coefficient
  of ordinary compact theta. Apply
  [`twistedThetaSpectrum`](TwistedThetaSpectrumProof.md) with the weighted
  character hypotheses, then `EndoscopicSpectrum.linear` for the span.
* Let \(E_f\) be the span of forms admitting an elliptic expansion for the
  endoscopic class of \(f\). Each such expansion gives the first alternative
  in `SpectralExpansion`. Inclusion of spans therefore gives the estimate
  on \(E_f\) from [`twistedTransferSpectrum`](TwistedTransferSpectrumProof.md).

On \(U\cap E_f\) both estimates apply, even when the two presentations of
a form use different labels. The measured identity in the common chart is
\[
  \epsilon(f)={}^c\theta(f)-{}^c\theta^{\mathcal E}(f)+\iota(c_f),
\]
where \(\iota\) includes a compact class and the theta terms use the bottom
identification. `MeasuredPair.difference` uses ordinary minus endoscopic
theta, as obtained by moving the lower terms across the equality for
\(I^{\mathcal E}-I\) on p. 976. The definition of \(\varphi\) after (5)
on p. 977 prints the reverse order. The height change respects subtraction
and the compact inclusion. By the [compact correction argument](EpsilonSpectrumProof.md),
the difference plus this finite Fourier polynomial has rapidly decreasing
coefficients and a coroot-rational spectral extension.

## Adding induced forms and passing to the lift

For \(\pi\le (U\cap E_f)+Z\) write each \(\chi\in\pi\) as \(\rho+\psi\)
with \(\rho\in U\cap E_f\) and \(\psi\in Z\). Pulling a lattice point
back to a height \(a\) identifies the contribution of \(\psi\) with
\(E(\psi)(f)(a)=0\). The whole sequence thus agrees with that for
\(\rho\), so both estimates hold on \(\pi\). Application to a given
family of tempered forms requires the indicated containment.

The height change preserves the underlying test function, its class
and its orbital evaluations. The lift therefore retains bi-invariance
and has regular values \(I^{\mathcal E}-I\) on the given common regular
locus. Finally `orbitalClassCoefficient` identifies its coefficients
against pullbacks of forms in \(\pi\) with the class coefficients. Their
rapid decay and the equality of their Fourier series give the required
Schwartz representative and rationality.
