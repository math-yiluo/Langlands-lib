# Compatible Haar measures for both elliptic classes

In `Langlands.Endoscopy.EllipticSL2` let $F$ be a proper normed field of
characteristic zero and $d$ a nonsquare. Give $G=\mathrm{SL}_2(F)$ and the
norm-one torus $T$ with its [matrix topology](CentralizerTopology.md)
their Borel structures. For $u\in F^\times$ and Haar measures $\mu$ on
$G$ and $dt$ on $T$, `exists_regularMeasures` supplies a family
`RegularMeasures d u` satisfying [CompatibleOrbits](Orbital.md) at each
regular $z=a+b\sqrt d\in T$ ($b\ne0$). It uses the same $dt$ for both
representatives and all $z$. For the two distinct classes choose $u$ a
nonnorm. This realizes the measure convention for the elliptic orbital
difference in T. Kaletha, *Lectures on the Stable Trace Formula with Emphasis
on SL₂*, pp. 58–59, (2.5.1) (`singapore-endoscopy-beyond-2024`, PDF
pp. 71–72, SHA-256
`4ecb5b7137ac4cb5ed7d544e3801c69232653837252c2787a475e8cf70096951`).

`sl2_modular_eq_one` lifts the modular character to the units of the
nonnegative reals. Its kernel contains the commutator subgroup, which is
all of $G$ by the special linear group calculation with $2^2\ne1$.
The closed matrix embedding gives local compactness and second countability,
so triviality of the character implies right invariance of $\mu$.

`centralizerMeasure` pushes $dt$ through the continuous group isomorphism
`centralizerEquiv`. The resulting Haar measure is right invariant by
commutativity. Its image in $G$ is exactly the image of $dt$ under the
corresponding torus embedding. The centralizer is compact and hence closed.
The [quotient measure existence theorem](../../Analysis/Local/QuotientMeasureExistence.md)
now gives a regular, nonzero, right invariant measure on its left quotient
with the Weil integral formula. Choosing these measures for both indices
and all regular points proves the assertion.

`torusProbability` normalizes Haar measure by the whole compact torus.
`exists_regularMeasures_probability` takes this probability measure and
Mathlib's `MeasureTheory.Measure.haar` on $G$. The ambient normalization
remains arbitrary. For any such compatible family, [convergence](Convergence.md)
holds for continuous compactly supported tests.
