# The contragredient of a cuspidal segment

## Setting

Let \(F\) be a nonarchimedean local field and \(n\) a positive integer with
\(n\cdot 1_F\ne 0\). For every rank \(s\), the cover of \(\mathrm{GL}_s(F)\) is the
central extension by \(\mu_n(F)\) (`rootsOfUnity n F`) defined by the cocycle
\(K_s\) twisted by the determinant cocycle of \(H\) and \(c\). It carries the local
splitting data \(D_s\). A faithful character \(\varepsilon\) of \(\mu_n(F)\) with
values in \(\mathbb C^\times\) fixes the genuine category: a representation is
\(\varepsilon\)-genuine when the kernel \(\mu_n(F)\) acts through
\(\varepsilon\).

## The construction

A cuspidal segment \(\Delta=[a,b]_\rho\) of type `KPCuspidalSegment … ε` has
an irreducible, quasicuspidal, smooth, \(\varepsilon\)-genuine complex
representation \(\rho\) of the rank-\(r_0\) cover, with \(r_0>0\), as its base, an
integer start \(a\) and a positive length. Its positive step satisfies the
two-block reducibility criterion for \(\rho\).

`KPCuspidalSegment.contragredient` sends \(\Delta\) to a cuspidal segment of type
`KPCuspidalSegment … ε.inverse`, on the same covers \(K\), \(H\), \(c\), \(D\). This
is the cuspidal segment \(\Delta^\vee=[-b,-a]_{\rho^\vee}\):

- its base is the smooth dual \(\rho^\vee\), on which \(\mu_n(F)\) acts through
  \(\varepsilon^{-1}\);
- its interval is \([-b,-a]\), so the start is \(1-a-\ell=-b\) when the length
  is \(\ell=b-a+1\), and the length is unchanged;
- its step is the original positive step, and that step satisfies the
  two-block reducibility criterion for \(\rho^\vee\).

The lemma `KPCuspidalSegment.contragredient_val` records that the underlying
presentation is `KPSegment.contragredient` of the original presentation,
by definition.

## Proof

The base \(\rho\) is irreducible and quasicuspidal, so
`KPCuspidalSegment.base_isAdmissible` shows that it is admissible. Admissible
smooth duality preserves irreducibility. The opposite Jacquet pairing shows
that \(\rho^\vee\) is quasicuspidal. Duality for the two-block normalized
products shows that the reducibility criterion holds for \(\rho^\vee\) with the
original step.

## Source

Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group*, Represent. Theory 27 (2023),
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659), §7.1, p. 1082
(PDF p. 42).

- Definition 7.1 defines the segment \([a,b]_\rho\) for an irreducible cuspidal
  \(\rho\) of positive rank and the dual segment
  \(\Delta^\vee=[-b,-a]_{\rho^\vee}\). This module constructs that dual segment.
- Proposition 7.2 uses \(\Delta^\vee\) at the inverse central character
  \(\omega^{-1}\) in the identities
  \(\Pi(\Delta)_\omega^\vee=\overleftarrow{\Pi}(\Delta^\vee)_{\omega^{-1}}\),
  \(Z(\Delta)_\omega^\vee=Z(\Delta^\vee)_{\omega^{-1}}\) and
  \(L(\Delta)_\omega^\vee=L(\Delta^\vee)_{\omega^{-1}}\). The construction here supplies
  the dual segment in those identities. This module does not prove them.
- §4.1 (p. 1063, PDF p. 23) fixes the faithful action of the kernel on the
  genuine representations.
