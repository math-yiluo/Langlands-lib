# Positive masses of matched centralizers

`MatchedPositiveStatement` of [UnitRealizationSteps](UnitRealizationSteps.md)
compares two kinds of data at corresponding regular points of a nonstandard
triple: the discriminant factors and the masses of the positive parts of the
stabilizers. This module isolates the equality of the masses.

All declarations are in `Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.Realization`.

## The statements

`MatchedMassStatement` has the same quantifiers and hypotheses as
`MatchedPositiveStatement`. For every rank bound $n$ there is a bound $N$.
Let $F$ be a nonarchimedean local field of characteristic zero whose residue
characteristic $p$ exceeds $N$, let $K$ be an algebraic closure, and let
`T : Triple A B` be a nonstandard triple whose character ranks are at most $n$
and whose scales `T.b i` are positive $p$-units (`RatPrimeUnit`). Fix ambient
Haar measures `dg` and `dh`, a regular toral point `X`, and measure families
`D` at `X` and `E` at `T.toLeviTriple.lieMap X` that are matched in the sense
of `LeviTriple.MatchedMeasures` of [TripleTransfer](TripleTransfer.md). Then
for all indices `i` of `D` and `k` of `E`,
$$dt'_k(T'^{+}_k) = dt_i(T_i^{+})$$
in $[0, \infty]$, where $dt_i$ is the stabilizer measure of `D.measures i`,
$dt'_k$ that of `E.measures k`, and $T_i^{+}$, $T'^{+}_k$ are the sets
`positiveStabilizer` of rational stabilizer points $t$ with $t^{p^m} \to 1$.

`MatchedPositiveReductionStatement` is the implication
`MatchedMassStatement → MatchedPositiveStatement`. The remaining conclusions
of `MatchedPositiveStatement` do not involve the matching of measures: that
$0 < dt_i(T_i^{+}) < \infty$, which holds for every Haar measure on the
stabilizer of a rational point of a regular toral class, and that the
discriminant factor of `D.point i` is positive and equal to that of
`E.point k`, which concerns the discriminants alone.

`CentralizerIsogenyStatement` isolates the comparison of the stabilizers on
which the equality of masses rests. It has the same bounds and the same
hypotheses on `F`, `K` and `T` as `MatchedMassStatement`. For every regular
toral point `X`, all rational points `Y` of `stableToralClass A.pin X` and `Z`
of `stableToralClass B.pin (T.toLeviTriple.lieMap X)`, and every $F$-linear
isomorphism `e : centralizerLie A Y ≃ₗ[F] centralizerLie B Z` with
`T.toLeviTriple.IdentifiesCentralizers X Y Z e`, it asserts that there are
natural numbers $m$ and $k$, neither divisible by $p$, and homomorphisms
$f$ from the stabilizer of `Y` in the rational points of `A.group` to the
stabilizer of `Z` in those of `B.group`, and $g$ back, such that

- $f$ and $g$ are continuous, $g(f(t)) = t^m$ and $f(g(s)) = s^m$;
- there is an open neighbourhood $O$ of $0$ in `centralizerLie A Y` such that
  for $V \in O$, whenever $t$ is a Lie exponential of $V$
  (`IsLieExponential A.group V t`), $f(t)$ is a Lie exponential of
  $k \cdot e(V)$ (`IsLieExponential B.group (k • e V) (f t)`).

`MatchedMassReductionStatement` is the implication
`CentralizerIsogenyStatement → MatchedMassStatement`.

## Mathematical content

The stabilizer of a regular semisimple point is the group of rational points
of a maximal torus $T_i$, and the positive part is its pro-$p$ subgroup
$T_i(F)_{0+}$, which is open and compact. This gives a finite positive mass
for every Haar measure. The matching of Lie measures (`LeviTriple.MatchedMeasures`), together with the
comparison of group and Lie measures near the identity (`ExponentialMeasures`),
relates $dt_i$ and $dt'_k$ only on small neighbourhoods of the identity. The
equality of the whole masses uses an isogeny of the two centralizer tori.

For the simply connected groups of the triple the simple coroots form
bases of the cocharacter lattices. In these bases `T.j.push` sends the
simple coroot indexed by $\tau(i)$ to $b_i$ times the one indexed by $i$,
and the inverse has the reciprocal scales $1/b_i$. Choose a positive
integer $d$ prime to $p$ clearing the denominators of **both** maps.
For example, the product of the numerators and denominators of the
positive simple scales works because all scales are $p$-units. The same
$d$ clears the dual maps on character lattices.

In compatible Galois charts for the two centralizers, multiplying the
rational lattice map and its inverse by $d$ thus gives integral equivariant
maps. The resulting torus homomorphisms have composites equal to the
$d^2$-power maps. The forward homomorphism has derivative $d$ times the
centralizer identification, giving the local exponential comparison in
`CentralizerIsogenyStatement` with $m = d^2$ and $k = d$. Such an isogeny
restricts to a bijection of the pro-$p$ subgroups, as in
`Weighted.paired_positive_mass` of [PairedLocalMass](../Weighted/PairedLocalMass.md)
for measures satisfying `PairedHaar`. The comparison of discriminants is
`LieKernel.DiscriminantRatioStatement` of
[DiscriminantRatio](../LieKernel/DiscriminantRatio.md). The discriminants of
corresponding points differ by the product of the scales, which has absolute
value one when the scales are $p$-units.

Given the isogeny, the masses agree because the exponential charts turn the
matching of Lie measures into a matching of the Haar measures on a small open
subgroup, and a matching on one compact open subgroup propagates to every
compact open subgroup on which the homomorphism is injective with open image.

This module states these four propositions and proves none of them.
