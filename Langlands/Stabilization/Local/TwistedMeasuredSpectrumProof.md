# Proof of the finite Fourier correction

`twistedMeasuredSpectrum` proves
[`TwistedMeasuredSpectrumStatement`](TwistedMeasuredSpectrum.md).
Use the normalized orbital coordinates of `TwistedMeasuredDefect` and
the Fourier expansion of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VIII.1.7, pp. 950–952, with the
section \(\tilde\lambda(X_0)=0\).

## The compact summand

On a full lattice, suppose \(x=y+O.\mathrm{ofCompact}(c)\).
`finite_correction` takes as its exceptional set
\[
 Z=\{a\mid O.\mathrm{component}_a(O.\mathrm{ofCompact}(c))\ne 0\}.
\]
`orbitalClassCoefficient` makes this set finite independently of the
linear test. Linearity gives equality of the components of \(x\) and
\(y\) off \(Z\). For each linear test \(\chi\) the compact class has
rapidly decreasing coefficients and `compactSpectrum` writes its
Fourier series as the imaginary restriction of a regular function.
It is a Fourier polynomial since only the finitely many exceptional
heights can contribute. Its terms use the positive phase of VIII.1.7.
When the coefficients of \(y\) also decrease rapidly, both series with
the positive Fourier phase are summable at each point. Addition of the
series by `Summable.tsum_add` gives the identity
\(\widehat x_\chi(t)=\widehat y_\chi(t)+g_\chi(it)\) on the imaginary
torus. The correction theorem of `EpsilonSpectrum` applies with \(c\) and then with \(-c\), giving
the equivalence of the spectral conditions.

## One lift for all projected height charts

For the application in VIII.4.4, pp. 976–978, keep both local induction
hypotheses and the compatible germ expansions. For tests vanishing
near the exceptional classes, [`twistedMeasuredDefect`](TwistedMeasuredDefectProof.md)
gives epsilon as the sum of `R.difference` and a compact correction.
For the defect \(I^{\mathcal E}-I\), the bottom term moves across the
link identity, giving
\({}^c\theta-{}^c\theta^{\mathcal E}\) in `R.difference`. This reverses
the order printed after VIII.4.4(5) on p. 977.

Choose the linear lift of the realization
before choosing the torus projection, the height chart comparison or
the spectral tests. Thus the same lift works for all these choices.
The compact open subgroup giving bi-invariance may depend on the
input test.

`twistedLattice` identifies the twisted heights with the full projected
height lattice. `Epsilon.heightChange` gives a change of chart over
this identification. Every such change preserves compact inclusion, so
the preceding calculation applies to epsilon and the measured theta
difference there. Assuming rapid decay and coroot rationality for that
difference on the given family of linear tests, the spectral correction
theorem gives both properties for epsilon on their complex span.
The chart change preserves the underlying representative and regular
orbital evaluations. For a
linear test on compact classes, `orbitalClassCoefficient` identifies
its coefficients with those of the pulled back distribution on the
chosen representative. This gives rapid decrease and the asserted
coroot rationality for the same lift.
