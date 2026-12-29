# Stable orbital interpolation and conjugation

Arthur, *A stable trace formula. I. General expansions*, §1, pp. 16–21,
uses (1.4) for the lift ratio and (1.6) for its compatibility with
stable sums. Page 21 describes stability through the closed span of
strongly regular stable orbital integrals.
`OrbitalInnerInvarianceStatement` gives a test space version with the
topology specified explicitly. It assumes `OrbitalRegularityStatement`
and `RegularConjugationStatement`.

Let the geometric tests be smooth and compactly supported modulo the
center, and assume `ApproximatesSmooth`, pointwise density in the smooth
space with the same central law and support condition. For every lift
on component $j$ satisfying `OrbitalRatio`, the corresponding orbital
basis form respects the inner relations on $j$. Thus it kills a test
whose restriction to $j$ is a finite linear combination of differences
$b(y^{-1}xy)-b(x)$ for regular component functions $b$. Only the
restriction to this component is relevant.

Now assume `RegularNormalization`. This supplies compatible measures
on lifts of strongly regular stable classes, convergence, the common
ratio convention and detection of stable nullity by the measured sums.
A test whose restriction to **each** component belongs to its smooth
inner relations is stably null.

Let $W$ be the complex span of the basis-normalized `regularStableSum`
forms. For a linear form $d$ on the test space, the following are
equivalent.

1. $d$ vanishes on `stablyNull`.
2. On every finite-dimensional subspace of tests, $d$ agrees with some
   member of $W$ that can depend on the subspace.
3. The function $f\mapsto d(f)$ belongs to the closure of $W$ in the
   product topology on complex functions of tests.

In particular every stable form in this sense annihilates the stated
componentwise relations. These equivalences use only the indicated
test space and do not assert convergence in a stronger distribution
topology.
