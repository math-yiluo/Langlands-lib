# Local inputs for the twisted tempered trace criterion

`TraceCriterion.Reduction` states a conditional form of
`TemperedTraceStatement`. Its five hypotheses separate the two directions
of the kernel criterion. The continuous family then uses only the kernel
criterion and the behaviour of orbital integrals under height multipliers.
The hypotheses are propositions, with no proofs assumed by the environment.

Throughout, \(F\) is a characteristic zero nonarchimedean local field in
`Type`. Use the rational origin and Haar measure of a `SourceSpace`, the
unitary character and fixed-center condition of `AdmissibleCharacter`,
and the finite-length representations of `TemperedOmega`. The universe
of their carriers is arbitrary and fixed throughout the implication.
Write \(C_x(p)=x^{-1}p\theta(x)\) in left coordinates.
The reference is J.-L. Waldspurger, *La formule des traces locale tordue*
(arXiv:1205.1100v2). The following formulations isolate consequences or
ingredients of the arguments there and specify the additional compatibility
needed for the chosen coordinates and measures.

## Characters and the Weyl formula

`Characters` asks for a representative \(\Theta\) for each trace such
that \(\Theta f\) is integrable with integral equal to the trace for every
compact smooth test \(f\). On strongly regular points it requires
\(\Theta(C_x(p))=\omega(x)\Theta(p)\). The sign of the exponent follows
from \(\pi(\theta(x))A=\omega(x)A\pi(x)\) in §2.5, pp. 36–37.
The assertion includes the choice of a representative satisfying this law
pointwise on these orbits.

`Weyl` isolates the following implication of twisted Weyl integration
(§§4.1–4.2, pp. 102–103). For an integrable complex function, vanishing
of every strongly regular orbital integral with **trivial** character
and discriminant normalization implies vanishing of the ambient integral.
The orbital integrals use the full stabilizer measures. In this direction
the measures may vary with the point since only vanishing matters.
The implication is formulated independently of the choice of character
and uses integration in the sense of `MeasureTheory.integral`.

## Realizing elliptic points and inducing traces

`EllipticAt` tests whether each rational cocharacter fixed by the twisted
point is central. For a nonelliptic strongly regular point \(p\) at which
\(\omega\) kills the full stabilizer, `EllipticLevi` asks for a `SourceLevi`
and a row \(q\) regular on both sides, elliptic in the Levi, with ambient
image exactly \(p\). The Levi character must be admissible. This is the
form of the elliptic Levi construction suggested by §4.1, p. 102, using
the centralizer of the split part of the fixed torus. The conclusion
includes the measure and character data in `SourceRestriction`, in
particular the identification of neutral stabilizer measures at all
common regular rows. Choosing a Levi subgroup alone would leave these
conditions to be proved.

`Induction` asks that the trace of each tempered twisted representation
of the Levi, applied to the normalized constant term, be the trace of
a single tempered twisted representation of the ambient group. The latter
may be reducible. The test on the Levi is specified by pointwise equality
to `ParabolicChart.constant`, including its modulus factor, the radical
integration and the \(\omega(k)\)-weighted average over the compact
subgroup. The source of the identity is §2.5, pp. 36–37. Its formulation
includes preservation of the conditions in `TemperedOmega`.

## An elliptic pairing

`locus M` is the strongly regular elliptic set.
`EllipticPairing` asks for positive real rescalings \(c(p)\) on that set
and a function \(Jf\) for every test. On a neighbourhood of any such
\(p\), contained in the set and allowed to depend on \(f\), one has
\[
             Jf(y) = c(p)\,\mathrm{fullIntegral}(p,f).
\]
The rescaling lets the stabilizer measures in `Source` be chosen
independently at each point. For every compact open \(V\) inside the set,
there must be a measure space \(I\) in `Type`, a complex weight \(a\),
and a family of actual tempered twisted representations \(\pi_i\), all
independent of \(f\), with integrable spectral integrand satisfying
\[
             \int_V Jf(y)\,dy =
                \int_I a(i)\,\mathrm{tr}_{\pi_i}(f)\,d\mu(i).
\]
There is no condition on \(Jf\) off the locus.

This derived pairing is motivated by §§5.4–5.5, pp. 126–127, and
the converse in §6.1, p. 128. Use an elliptically supported indicator
as the auxiliary test, with conjugation arranged so the variable test
is in the linear slot. The intended derivation requires proving that
the auxiliary test has zero proper constant terms, unfolding
the geometric side by Weyl integration, accounting for the discriminant
and stabilizer volumes, and expressing the spectral terms by tempered
traces. Local constancy after coherent normalization is also required.
The proposition explicitly includes these combined conclusions. The
module does not derive the pairing from a trace formula.
