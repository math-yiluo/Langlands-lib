# Comparing the two expansions after a common power

`fibreComparison` proves `FibreComparisonStatement`, the single-fibre step
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.7.4(i)–(ii), printed pp. 402–405, particularly (3)–(4) on
p. 404. The case without exceptional parameters gives the coefficient
comparison used in III.7.5(i), p. 405. The hypotheses `FibreExpansion`
supply the two scalar expansions, the class reduction data and the
translation law at a fixed Levi datum $i$ and stable parameter $c$.

## Normalization and support

Write $v=\operatorname{transfert}(\delta)$. The two fibre identifications
of `localCoefficient` put $\delta$ in `D.over c` and $v$ in `sourceOver M O`.
The integrals use the given measures, and translation acts by the transpose
of pullback on invariant tests. Each coefficient has distribution factor
modulo the annihilator of the constant term on tests. The ordinary weights
include the expansion signs. The endoscopic tensors use `ClassReduction.rho`
with the convention of II.3.8, pp. 292–294.

As in the scaled-root coordinates for II.3.3–4, pp. 282–285, write a
rational root as $m/N$ with $N>0$ common to the roots. The classes index
integral spans of numerators. Pullback by $P(a)=a^N$ converts its
logarithmic factor near one into
$\log |a^m-(a^m)^{-1}|_F$, with the residue-normalized absolute value.
The germs allow locally Haar-null exceptions. The power-saving estimates
in `Equivalent` apply to actual representatives on admissible domains.

## The powered chart

For each wall character with value $x$ at $a$, the geometric sum
$1+x+\cdots+x^{N-1}$ tends to $N\ne 0$ as $a$ tends to one. Thus $x^N=1$
implies $x=1$ on a neighbourhood. `regular_power` intersects these
neighbourhoods over the finite set of walls. This lets `powered` use the
generic equisingular support of the original chart for $z\circ P$. It
retains the rank and greatest lattice, takes the measures at $P(a)$ and
uses radius $d\circ P$. By `powerChart` the coordinate radius scales by
$|N|_F$, so the bound for $d$ acquires that factor. This works even when
$N$ is a nonunit.

## Descent and transport

`individual` applies `endoscopicIntegral_transfer` to the tuple supported
at $i$. By `weightedFamilySum_single` its transfer sum is $v$ and its
weighted sum is the individual integral at $\delta$. Applying the same
argument to the primed translates and using `moves` identifies the
individual integral at the primed input over $\xi(a)$ with the descended
integral at the translated $v$, near one in general position. This suffices
by `agree`, since $|\alpha(a)-1|_F>b\,d(a)$ with $b>0$ excludes each wall.

For each test, `pull_development` uses `powerChart` to pull back the
power-saving estimate and applies the single germ automorphism supplied
by `localCoefficient` to the expansion equality. This fixes the constant,
composes every intermediate coefficient with $P$ and commutes with the
finite sums. For each class $J$, `localCoefficient` gives a linear
equivalence $u_J$ of tensors whose effect after testing is exactly this
automorphism. The proof uses the same $u_J$ on both sides.

## The generator and the two comparisons

For every class other than the greatest, `classComparison` gives equality
of the original tensors. Applying $u_J$ gives `CentralPair.lower`. With
the two transported expansions this constructs a `CentralPair` at $v$,
so the support $O$, the supported lift of $v$ and this pair witness
membership in `comparisonGenerators`. If no parameter is exceptional,
`classComparison` also applies directly to the greatest class. This gives
`V.Compares` without assuming the regular identity.

In general the proof applies the first conclusion of `centralComparisonLaws`
to this pair. Induction handles the intermediate integrals. The regular
identity and equisingular expansions give agreement on generic translates.
The remaining greatest-class term has positive logarithmic degree, so
separation from constants gives both the tensor equality and the integral
equality at $v$. Injectivity of each $u_J$ returns the class equalities in
the original coordinates. Finally `individual` gives the required equality
of the individual endoscopic integral at $\delta$ and the invariant integral
at $v$. This argument requires no spanning assertion about other fibres.
