# Spectral bounds from the elliptic and projected expansions

`twistedTransferSpectrum` proves
[TwistedTransferSpectrumStatement](TwistedTransferSpectrum.md) by the
argument of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VIII.3.6, pp. 965–967. For a fixed class \(q\) write
\(q_y\) for its compact component at height \(y\). By `HeightChange.component`
the sequence to estimate for a form \(\chi\) is
\[
  x\longmapsto \chi(q_{e^{-1}x}),\qquad x\in\Lambda.
\]
The result is conditional on the given expansions. It does not assert
that they generate all tempered characters.

## Elliptic expansion

For each index \(j\) put \(c_j(y)=\pi_j(\Phi_j(y))\). If \(y\notin\Lambda\),
`LatticeDescent.separate` gives a period \(\nu\) with
\(\exp(i\nu(y))\ne 1\). The hypothesis on twists supplies a second
family in the specified subspace with the same transfer sum. By uniqueness
of the decomposition of \(\chi\) in that subspace the two families agree.
Consequently \(c_j(y)=\exp(i\nu(y))c_j(y)\) and each scalar \(c_j(y)\)
vanishes. This is a conclusion about the traces of the slices.

The support hypothesis also gives \(c_j(y)=0\) off \(\Gamma_j\).
Since each point of \(\Gamma_j\) has a positive multiple in \(\Lambda\),
[restriction](EndoscopicPeriodsProof.md) carries rapid decay and
coroot rationality from \(\Gamma_j\) to \(\Lambda\). Evaluating the sum
of dual transfers on a component and using the matching of slices gives
\[
  \chi(q_{e^{-1}x})=\sum_j c_j(x).
\]
The transfer maps on compact orbital classes include the fixed Haar
coordinates. The trace calculation inserts no extra index factor.

## Projected expansion and linearity

For a generator `ProjectedTerm`, the second coordinate distinguishes
points on each projection fibre and takes values in a finite set on the
orbital support. With the prescribed orbital slice identities, lower
spectral estimates and condition on the images of coroot rays,
[`Projection.projection`](InducedSpectrumProof.md) gives both estimates
for the projected sequence. This is the fibre calculation of (3) on
p. 967. Membership in the span supplies the linear combination in (2).

[`EndoscopicSpectrum.linear`](EndoscopicSpectrumProof.md) applied to
`fourierSeries` gives a submodule of sequences characterized by the two
estimates. It contains the finite sum in the elliptic case and the span
in the projected case. The same theorem extends the resulting estimates
from individual forms to their complex span.
