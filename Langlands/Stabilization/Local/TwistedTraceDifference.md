# Conditional comparison from separate imaginary traces

`TwistedTraceDifferenceStatement` gives a version of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.4.3, pp. 973–974, for the
[measured compact maps](TwistedConditional.md). It derives the
identity of continuations needed in that comparison from the
Fourier series of the individual maps.

Use a full lattice for the Levi heights and a probability Haar
measure on its imaginary torus. For a trace \(\chi\) on the compact
orbital quotient and an almost compact class \(q\), `VanishingTrace`
requires rapid decrease of
\[
 c(x)=\chi(\operatorname{component}_{e^{-1}x}q).
\]
The series with coefficients \(c(x)\) and **positive** exponential
phase must agree on the imaginary torus with a function satisfying
`Vanishes`. This includes rational continuation with the indicated
coroot poles and the zero chamber sum on sufficiently deep contours.
These are the separate inputs of VIII.1.7, p. 951, VIII.1.8,
pp. 952–953, and VIII.3.7, pp. 967–968. They are assumed on the
chosen traces for both theta maps.

The other inputs are a symmetric root set, a partition of unity,
the tested proper descent identities and lower comparisons of
`ThetaDescent`, joint separation by those tests and the traces, and
the two orbit laws in [regular generation](TwistedRegularSpan.md).
For any finite set capturing the ordinary minus endoscopic theta
difference, its trace polynomial then agrees with the difference
of the two continuations off a finite union of coroot divisors.
The identity is first obtained on the imaginary torus. Clearing
denominators twice lets one use finite Fourier inversion even where
a chosen denominator vanishes on this torus.

Under the additional invariant geometric equality VIII.4.3(1),
p. 973, the two theta maps agree as linear maps, as in VIII.3.8,
p. 968. The compact integral comparison in VIII.3.9, p. 969,
holds for all the supported decompositions in
[regular transfer](TwistedRegularTransfer.md). For every geometric
form with strongly ambient-regular support such a decomposition
exists. Support of a stable term means support over finitely many
labels in the specified locus. Its interpretation on an auxiliary
regular locus requires the corresponding property of the label
fibres. The same measured auxiliary rows are used throughout.
