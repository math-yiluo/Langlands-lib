# Rational weighted characters in the height variable

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.5.2, printed p. 1066 (PDF p. 506), define the rational weighted character at
height $X$ by integrating over the imaginary axis. The assertion that this is a
Schwartz function for a compact test also enters IX.5.3 (1), printed p. 1067.

## Fourier convention

Fix an inducing representation $\tilde\pi$. Take the chamber and intertwining
data of `RationalWeightedCharacter` with $a=\mathcal A_{\tilde M}$, a real
inner product space. Let $t^\flat=\langle t,\cdot\rangle$ and put
$\lambda(t)=2\pi i t^\flat$, using `IntertwiningFamily.imag` for the inclusion of
the imaginary axis. For $T(t)f$ the operator of the induced representation at
$\lambda(t)$ and `tr` the trace, `IntertwiningFamily.rationalAxis` evaluates
`rationalWeightedCharacter` at these data. Write this value as $J_f(t)$.
`IntertwiningFamily.rationalHeight` is
\[
 J^{\mathrm{rat},\tilde G}_{\tilde M}(\tilde\pi,X,f)
   =\int_a e^{-2\pi i\langle t,X\rangle} J_f(t)\,dt.
\]
This uses `WeightedReal.heightCoefficient` with Euclidean volume in the
$t$-coordinate. In MW's notation $d\lambda$ is its pushforward under
$t\mapsto\lambda(t)$ with these dual measure choices.

## Hypotheses and conclusions

Use a real manifold $G$ for the twisted space, a smooth height map $H:G\to B$
and a continuous projection $p:a\to B$. The rapid decay and regularity on the
imaginary axis from IX.5.2 enter `RationalHeightStatement` as an explicit
hypothesis. There is a linear family of Schwartz functions $J(f)$ on $a$ that
agrees with $J_f$ almost everywhere for each compact smooth test $f$. This avoids
prescribing the point values of operator inverses at exceptional parameters. We
also assume `WeightedReal.HeightModulation` for $J$ (multiplication of a test by a
height character induces translation with a constant phase), and continuity in
$f$ of the height integral at each $X$. The statement does not establish these
representation-theoretic inputs or the extension by linearity to the entire
tempered distribution space.

Then $J_f$ is integrable, the height integral is Schwartz in $X$, and $p$ maps
its support into the image under $H$ of the support of $f$. For each $X$ there
is a unique continuous complex-linear extension to `WeightedReal.almostCompact`
with its cutoff topology. `extendHeight` evaluates a compact-test functional
on the test obtained by multiplying the almost compact input by $b\circ H$.
For any smooth compactly supported $b$ with $b(p(X))=1$, this computes the
extension at $X$. These are consequences of the Fourier integral and the
localization theorem `WeightedReal.heightLocalization` for MW V.1.2.
