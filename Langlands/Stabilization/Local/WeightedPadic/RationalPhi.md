# The weighted character map in the original rational coordinates

`RationalPhiStatement` applies the localization and extension argument of
Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2,
§6.4 pp. 132–137 to `SourceLevi X M`. The source field has characteristic
zero and is nonarchimedean. In the notation of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.6 pp. 197–198,
`PhiMap X M` has type
\[
 C^\infty_{\rm ac}(\widetilde G(F)) \longrightarrow
 I_{\rm ac}(\widetilde M(F),\omega).
\]
Here \(X\) describes \(\widetilde G\). The source uses `Weighted.twistedHeight`
and the target is `(Weighted.sourceChart M).almost.Q`, the quotient by the
common kernel of the extended normalized regular orbital forms. In both
cases a test must have one compact open level and compact support after
each finite height cutoff. Neither type requires a choice of lattice basis.

## Coefficients

Let \(e,g\) identify the realized Levi and ambient heights with full lattices
\(\Lambda,\Gamma\) respectively. Write \(p\) for `Weighted.leviHeight L.L`,
the affine projection **before** either change of coordinates. A
`RationalFamily` assigns a distribution \(J(\tau,s)\) on ambient compact
smooth tests to every `TemperedOmega M` and \(s\) in the imaginary torus
of \(\Lambda\). For additive Haar probability \(\sigma\) on this torus,
`rationalCoefficient` is
\[
 J(\tau,y,f)=\int \operatorname{phase}(-e(y),s)\,J(\tau,s)(f)\,d\sigma(s).
\]
The first conclusion gives \(J(\tau,y,b(H_G)f)=b(p(y))J(\tau,y,f)\)
for every compact test and every multiplier on the ambient height image.

Write \(f_z\) for a single height slice. For almost compact input,
`IsRationalPhi` requires
\[
 \operatorname{tr}\widetilde\pi_\tau(\varphi_y)
    = J(\tau,y,f_{p(y)})\qquad ([\varphi]=\Phi(f))
\]
for **every** output representative and all \(\tau,y\). The trace uses
the Levi source measure. `IsCompactPhi` requires the same equality with
the whole compact \(f\) on the right. The assertion gives a unique map
on almost compact tests, selected by `rationalPhi`, and characterizes its
restriction `rationalPhiCompact` as the unique map with the compact identity.

## Hypotheses and derivation

`SpectralInput` identifies the trace of the supplied `TemperedModel` on
each representative with `TemperedOmega.traceAt` and its weighted transform
with \(J\). It assumes continuity, the two level vanishing conditions,
compact Paley–Wiener with level control, and a `DescentSeries` for each
inducing family and test. This is a conditional reduction. In particular,
the statement does not construct the model, require a separate condition
on the character beyond these hypotheses, or verify that \(J\) comes from
intertwining operators.

`PaleyWienerRealizationStatement` supplies localization and separation.
The additional ambient equivariance hypothesis uses `basedAmbient L g`
and the pullback dual to `projectLinear L e g`. If \(z\) is the image of
the Levi origin, the based chart subtracts \(g(H_G(z))\). Hence the
multiplier corresponding to \(b\) in those coordinates is
\(w\mapsto b(g^{-1}(w+g(H_G(z))))\). `RationalHeightsStatement` and
`HeightSupportStatement` give the asserted affine support law as well as
the Levi trace support needed in `WeightedCharacterPhiStatement`.

Return the output of that construction to the original quotient by
`restoreClass`. By `HeightCoordinatesStatement` this preserves evaluations
and carries the component at \(e(y)\) to the one at \(y\).
`Spectral.HeightCutoffStatement` identifies the trace coefficient of a
compact representative with its ordinary twisted trace on the single
slice. A second cut at that same height fixes the slice, so the displayed
identity also describes the coefficient of an almost compact class.
Separation on each compact component gives uniqueness even for the
restriction to compact inputs.

## Further conclusions

`RationalPhiLaws` also gives the following conclusions.

* Each input level admits one output level for representatives of all
  almost compact images at that level.
* On every regular orbit of height \(y\), multiplying the input by an
  ambient height multiplier \(b\) multiplies the output evaluation by
  \(b(p(y))\), as in (10).
* For each compact input level there is a uniform level for the compact
  realizations in (9), simultaneously for every finite Levi multiplier
  \(b\). The required traces of their slices are \(J(\tau,y,f)b(y)\).
  Every such realization has regular evaluation equal to the evaluation
  of the compact map times \(b(y)\) at that orbit, whenever the trace
  identities hold. Here \(b\) already denotes the conjugated multiplier
  in the source convention.
* Cutting down to a compact test by any multiplier taking value one at
  the relevant height gives the extended orbital form on the Levi, or
  the extended weighted coefficient at the projected height on the
  ambient space.
