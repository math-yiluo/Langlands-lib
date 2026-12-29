# The three comparisons for a single real Levi datum

`RealSingleComparisonStatement` combines the two identities of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, IX.7.5, pp. 1110–1111,
with the spectral argument of IX.7.4, pp. 1108–1110. It states the resulting
implication for IX.6.11(A)–(C), pp. 1100–1101, in the proper Levi case. The
triple is quasisplit with inner twist. Everything is read at one relevant
elliptic datum $M'$ for the Levi, without adjoining other real components.

## Maps and equalities

Use `RealSingle` with input $f$ in the space of $K$-finite invariant tests
and output in the almost compact stable space of $M'$. For each of rational
theta, compact rational theta and compact theta, the first map is the sum
of transferred stable rows with the endoscopic factors of IX.6.6. The
ordinary map is taken in the component coordinates of `RealSingleGeometry`
and then transferred. In that order the conclusions are

* **(A)** `D.Q.first = D.rationalTheta`, `D.B.first = D.compactRational`
  and `D.F.first = D.compactTheta`.
* **(B)** $cI^E(M',\delta,f)=cI(\operatorname{transfer}(\delta),f)$ for
  every stable orbital distribution in `D.regular` and all inputs. The
  ordinary side uses dual transfer and the weighted normalization of
  `RealIntegralNode` in IX.5.13.
* **(C)** On all stable normalized tempered inputs `P.A₀`,
  $\sum_s i_s(1\otimes\operatorname{transfer})\sigma_s
  =\rho\circ\operatorname{transfer}$. The left map is `P.rho h` from
  `FirstSpectrum`. Its lift uses the stable range condition `h`.

## Hypotheses

`RealSingleGeometryStatement` and its inputs apply to these same maps. They
require the link and induction data in `OrbitalData` and `ThetaData`, including
V.1.13 above the bottom, the ordinary weighted support bound, matching of
escaping distributions, finite types for the compact theta difference and
stable support detection. The compactness and the splitting of this
difference are conclusions of that argument.

The ordinary rational height formula on transferred distributions uses the
Levi pairing `I`, constant term `R`, and the Schwartz Fourier convention of
`heightCoefficient` on the imaginary axis. Assume the stable summand formula
`P.Fourier`, compatibility `P.Matches` and agreement of the zero-shift
reading with `P.Y`. For compact rational theta, assume deep chamber
cancellation after ordinary transfer and on the individual stable summands.
The first-map formulas on both rows come from `RealFirstSpectrumStatement`.

The remaining hypotheses are those of `RealSpectralComparisonStatement`.
They include the chamber partition, cuspidality of the two rational
differences, elliptic detection, entire spectra and shift independence on
compact classes, and finite polar bounds uniform on each fixed set of types
for the two compact rational maps. The elliptic tests on `L` use complex
interpolation off the exceptional hyperplanes. The tensor difference on
elliptic inputs must come from $U\otimes L$, and the height transform on
the full tensor space must be injective. The statement is conditional on
these analytic, representation theoretic and transfer inputs.
