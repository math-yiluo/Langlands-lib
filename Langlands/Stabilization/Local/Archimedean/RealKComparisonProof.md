# Comparison on a real K-space under (Hyp)

`realKComparison` proves [`RealKComparisonStatement`](RealKComparison.md)
for a proper Levi. It combines the geometric and spectral arguments of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.7.4, pp. 1107–1110. The proof takes (Hyp), the equality of **invariant**
weighted integrals, as a premise. The equality of **compact** integrals
will follow from the equality of compact theta maps.

## The two differences

Write $c,B,Q$ for compact theta, compact rational theta and rational theta
at the bottom Levi, and use primes for their endoscopic counterparts.
In $Q$ and $Q'$ the respective outer maps act on the same top compact
inclusion `D.B ⊤`. Write $T$ for `D.transfer`, the sum of dual transfers
on orbital presentations. Applying
[`RealKGeometryStatement`](RealKGeometry.md) with (Hyp), induction, the
links and support hypotheses gives the two identities on p. 1108
\[
  \sum_e cI^E_e(d_e,f)-cI(Td,f)
     = I^M(Td,c'f-cf), \tag{1}
\]
\[
  c'f-cf = (B'f-Bf)+(Q'f-Qf). \tag{2}
\]
It also places $c'f-cf$ in `realCompactClasses D.chart`. Thus (2) has a
compact left side even though each map takes values in almost compact
classes. We keep (1) for the last step.

## The tensor difference on elliptic inputs

Apply [`RealEndoscopicRhoStatement`](RealEndoscopicRho.md) to the first
rational maps `F` with the stable Fourier identities, constant term and
transfer compatibilities, separation and spanning hypotheses. This gives a
linear map $\rho'\colon O\to U\otimes_{\mathbb C}O$ with the endoscopic
height formula for $Q'$ and, for every tempered presentation $q$,
\[
  \rho'\Bigl(\sum_e \operatorname{transfer}_e(q_e)\Bigr)
       = \sum_e \rho_e(q_e),
\]
where $\rho_e$ denotes `FirstSpectrum.rho`. For $\pi\in\mathrm{ell}$,
choose the one presentation supplied by the elliptic hypothesis. Substitution
identifies $\rho'(\pi)-\rho(\pi)$ with the difference known to lie in the
image of $1_U\otimes (L\hookrightarrow O)$. This use of a witness leaves
the formula for arbitrary $q$ available.

## Chamber cancellation and possible poles

For the endoscopic compact rational map $B'$, apply the second conclusion of
[`RealEndoscopicBoundsStatement`](RealEndoscopicBounds.md) with the subtype
of elliptic inputs as index. The shifted transfer identity, bounded transfer,
assembly and stable cancellation give a common depth for all elliptic inputs
and all tests in any fixed `types Ω`. For a given test $f$, choose such an
$\Omega$ containing its types and use that depth.

At shift zero the same transfer identity and the stable polar bounds give,
by [`RealEndoscopicPolesStatement`](RealEndoscopicPoles.md), a finite family
of exceptional hyperplanes for $B'$ at fixed $\pi$ and $\Omega$, uniform in
$f$. For $B$ both estimates are hypotheses. In each case `typeEq` identifies
the tests in `T.types Ω` with those in `types Ω` for the polar estimate.

## Recovering the comparisons

At shift zero the readings `Y` agree with `Y₀`, so the ordinary and endoscopic
height formulas use the same Fourier pairing. Its injectivity on tensors is
the first conclusion of [`RhoSpectrumStatement`](RhoSpectrum.md), applied
with separation at zero, twist realization and dense interpolation. These
facts, (2), compactness, the elliptic range condition and the two estimates
supply the inputs of
[`RealSpectralComparisonStatement`](RealSpectralComparison.md) together with
the assumed cuspidality, elliptic detection, compact spectral properties,
chamber partition and gamma and interpolation data. This is the spectral
step of IX.7.4(3) and pp. 1109–1110. It yields
\[
 Q'=Q,\qquad B'=B,\qquad c'=c,\qquad \rho'=\rho.
\]

Replacing $\rho'$ by $\rho$ in the presentation formula proves the ordinary
coefficient identity for every $q$. For any orbital presentation $d$, the
right side of (1) now evaluates a linear form at zero. Equality on every test
$f$ gives equality of the two distributions. Finally the last implication of
`RealKGeometryStatement` applied to $c'=c$ gives agreement of any linear map
realizing the first compact integrals with `realComponentSum D.O` on
$\operatorname{range} T$. No value outside that range is prescribed.
