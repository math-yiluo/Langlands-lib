# Regular support and the measured comparison

`TwistedRegularSpanStatement` relates the linear extension of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.5, p. 196, to the hypothesis in vol. 2, VIII.4.3(1),
p. 973, and the comparison of compact integrals in VIII.3.9, p. 969.
It concerns a twisted Levi \(\tilde M\) in \(\tilde X\) over a
nonarchimedean local field of characteristic zero.

Use the [measured point presentation](TwistedGeometric.md) on the
Levi. It requires generation in the closure of each finite union of
rational orbits carrying a form, and preservation of finite relations
by the point rows. Assume the
[transport](Weighted/OrbitTransportStatement.md) and
[character](Weighted/OrbitCharacterStatement.md) laws. In particular,
conjugation scales the ordinary generator by the character and the
measure ratio, and a nonzero generator has trivial character on the
full rational centralizer.

Inside `sourceGeom M`, the distributions belonging to `regularGeom L`
then form the complex span of `regularEvaluations L`. These are the
normalized evaluations on the Levi at points strongly regular also
in the ambient space. The assertion uses the algebraic span. Indeed,
a regular semisimple orbit is closed by properness of the quotient
orbit map. Its generators lie on one line by transport. Whenever that
line is nonzero, interpolation on the single orbit supplies a test
with normalized orbital integral one, so the normalized evaluation
spans the line.

Consequently `EndoscopicWeightedIdentityRegular C`, with its dual
Levi and ambient test Haar lines, is equivalent to vanishing of the
entire [regular defect](TwistedRows.md) \(I^{\mathcal E}-I\).
For every [measured pair](TwistedMeasuredDefect.md) with this point
presentation, the proper row comparisons and both top identifications
extend by linearity to all of `regularGeom L`. This gives `OnRegular`
in [the conditional comparison](TwistedConditional.md). The other
hypotheses there, including the analytic comparison on elliptic tests,
remain necessary inputs to that implication.
