# Four steps of the characteristic-zero unit realization

`PrescribedDiagrams.UnitRealizationStatement` of
[UnitTransferReductionByDiagram](UnitTransferReductionByDiagram.md) is the
passage of Waldspurger, *L'endoscopie tordue n'est pas si tordue*, §§1.7 and
4.10, to the stable Lie families of [PairedLocal](../Weighted/PairedLocal.md)
at the full Levi pair. Fix a nonarchimedean local field $F$ of characteristic
zero, residue characteristic $p$ and algebraic closure $K$, and a nonstandard
triple `T : Triple A B` whose scales are positive $p$-units. This module splits
the realization into four statements, by the kind of mathematics each needs,
and states `UnitRealizationReductionStatement`: the four together give
`UnitRealizationStatement`. Every statement takes a rank bound $n$ and gives a
bound $N$ before the field, and asks for $p > N$ and character ranks at most
$n$, as the target does. This module states these results and proves none of
them.

All declarations are in `Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.Realization`.

## Definitions

- `pointTransport φ X` moves the values of a toral point `X : ToralPoint D K`
  to the separable closure of $F$ along an $F$-isomorphism
  `φ : SeparableClosure F ≃ₐ[F] K`. The parameters of the families live over
  the separable closure; the triple and its classes live over $K$.
- `GaloisRealizes A π σ φ` says that for every $\tau$ in the Galois group of
  the separable closure, `σ (π.proj τ)` is the ordinary Galois action
  `A.pin.galoisAction` of the pinning of `A` at $\varphi \tau \varphi^{-1}$,
  the action on the characters of the chosen maximal torus. This is not the
  star action `pinningStar` of [StarAction](../../GroupScheme/Reductive/StarAction.md),
  which corrects the ordinary action by a Weyl element so that it preserves
  the chosen simple roots. The two agree exactly when the chamber of the
  pinning is rational (`DiagramPinned.RationalChamber` of
  [DiagramStandardLevi](../Weighted/DiagramStandardLevi.md)), as it is for both
  groups of a nonstandard triple (`T.chamber₁` and `T.chamber₂`, fields of `LeviTriple`). Then
  the unramified quotient `π` onto $\Gamma$ and the action `σ` of $\Gamma$ on
  the based root datum realize the quasi-split form of `A`.
- `positiveStabilizer A Y` is the set of rational points $t$ of the stabilizer
  of `Y` with $t^{p^k} \to 1$ as $k \to \infty$. This is the test by iterated
  powers that defines the subgroup `torusPositive` of a torus in
  [TorusPositive](../Weighted/TorusPositive.md), which enters
  `StableLieFamily.positiveStable` in [PairedLocalMass](../Weighted/PairedLocalMass.md).
- `positiveSum D f`, for a measure family `D : StableFamily dg X` of
  [TripleTransfer](TripleTransfer.md), is defined for every `X` as
  $$\sum_i |D(Y_i)|^{1/2}\, \bigl(dt_i(T_i^{+})\bigr)_{\ge 0}\, \int_{T_i(F)\backslash G(F)} f(\mathrm{Ad}(g^{-1}) Y_i)\, dq_i(g),$$
  where $Y_i$ are the representatives, $|D(Y_i)|^{1/2}$ is
  `lieDiscriminantFactor`, $dt_i$ and $dq_i$ are the centralizer and quotient
  measures of `D.measures i` and $T_i^{+}$ is `positiveStabilizer A Y_i`.
  The mass $dt_i(T_i^{+})$ lies in $[0, \infty]$, and the Lean definition
  takes its nonnegative real part $(\cdot)_{\ge 0}$ with `ENNReal.toNNReal`,
  which sends an infinite mass to zero. Infinite masses do occur at singular
  points: at $X = 0$ in split $\mathrm{SL}_2$ the stabilizer is the whole
  group, and $T^{+}$ contains infinitely many disjoint conjugates of one
  compact open subset of the first congruence subgroup, all of the same
  measure. The steps below apply `positiveSum` only when `ToralRegular X`
  holds. Then the stabilizer of each $Y_i$ is a maximal torus, $T_i^{+}$ is
  its compact open positive subgroup, the mass is finite and positive, and the
  formula is the sum of products of finite numbers stated above without the
  conversion.
  The integrand $g \mapsto f(\mathrm{Ad}(g^{-1}) Y_i)$ is invariant under
  $g \mapsto tg$ for $t \in T_i(F)$, so it lives on the quotient
  $T_i(F)\backslash G(F)$ by left multiplication, on which $dq_i$ is given
  (`ActionOrbital.orbitalIntegral` with `LeftQuotient`).
  Since $dq_i$ is the quotient of the fixed ambient measure by $dt_i$
  (`IsCompatible`), scaling $dt_i$ by $c$ scales $dq_i$ by $c^{-1}$, so for
  regular `X`, where the masses are finite, each product of the mass and the
  orbital integral does not depend on the choice of $dt_i$. This is the same
  normalization as `positiveStable`.

## The four steps

`RealizationBoundsStatement` gives the four numerical conclusions of the
target: $2 < p$, `WaldspurgerGood n p`, `T.j.LatticeCompatible p` and
`GoodResidueCharacteristic T.j` for the residue field. They are conditions on
$p$ relative to the root data and the scales, and they split into two kinds.

The rank bound gives $2 < p$, `WaldspurgerGood n p` and the two Coxeter
inequalities of `GoodResidueCharacteristic`. `WaldspurgerGood n p` is more
than an inequality: besides $n + 2 \le p$ it asks for the saturation and
affine relation tests and a Coxeter test on every root datum of rank at
most $n$ ([GoodPrime](../Weighted/GoodPrime.md)), and these hold for $p$
larger than a bound depending only on $n$. By definition
`GoodResidueCharacteristic T.j k` is the conjunction of `GoodPrime T.j p`
with `GoodCharacteristic k` for the bases of `A` and of `B`, where $p$ is the
characteristic of `k` ([PairedCharacteristic](../../Ngo/Nonstandard/PairedCharacteristic.md)).
The two `GoodCharacteristic` clauses are the inequalities
$2\,h < p$ for the Coxeter bounds $h$ of the two bases, which hold for $p$
larger than a bound in the rank.

The remaining clause `GoodPrime T.j p` of `GoodResidueCharacteristic`, that
$p$ is prime and divides neither index of the character lattices under
`T.j`, is equivalent for prime $p$ to `T.j.LatticeCompatible p` by
`Ngo.Nonstandard.padicComparison`. So the fourth conclusion contains the
third, and neither follows from a rank bound alone: the indices can be
arbitrarily large at a fixed rank, for instance when both rational lattice
maps of the split $\mathrm{SL}_2$ self-triple are multiplied by an integer
$m$. Multiplying by $m = p$ gives indices $p$ and $1$ at arbitrarily large
$p$, with the same rank, Weyl order and Coxeter numbers; the hypothesis that
the root scales are $p$-units excludes this. What holds under that hypothesis
is that the indices are prime to $p$, by a localized coroot argument, which
supplies both `T.j.LatticeCompatible p` and the clause `GoodPrime T.j p`.
Both groups are simply connected, so the coroots span the cocharacter
lattices, and `T.j` sends each coroot of the first datum to a positive
$p$-unit multiple of the corresponding coroot of the second
(`LeviTriple.coroots`). After localization at $p$, `T.j` is therefore an
isomorphism of cocharacter lattices, and by duality of character lattices.
This is only a localized isomorphism, not an integral one.

`UnramifiedActionStatement` takes reductive integral models of both groups.
It gives a finite group $\Gamma$ of order prime to $p$, a common action `ρ` of
$\Gamma$ on the two based root data of `T.j`, the full Levi pair `M` of `ρ`, an
unramified quotient `π` of the Galois group onto $\Gamma$, an identification
`φ` of the separable closure with $K$, an invariant real frame `e` of the
cocharacters of the first datum, and a bijection `j` of the regular rational
parameters of the two data, with the following properties. Both
`GaloisRealizes` hold. `MapsRegularParameters` holds for `j` for every proof
of `ToralUnits T.j`. Every rational regular toral point `X` has a parameter,
the orbit of `pointTransport φ X`. The orbit of the transported image
`T.toLeviTriple.lieMap X` is the parameter `j b` of the second datum. The
mathematics is that of §1.7 of the source. A group with a reductive model over
the integers is unramified, so its Galois action factors through a finite
unramified quotient generated by Frobenius, which may be taken common to both
groups compatibly with `T.j` and acting faithfully. Its order is the least
common multiple of the orders of the Frobenius action on the two data, and so
it is prime to $p$ for $p$ large compared with the rank.

`HyperspecialFamilyStatement` is about one quasi-split pinned group `A` whose
chamber is rational (`A.RationalChamber`), with a reductive model `M₁`, an
unramified quotient `π` onto a finite group $\Gamma$ of order prime to $p$, an
action `σ` realizing the Galois action (`GaloisRealizes`) at the full Levi
subset, an ambient Haar
measure `dg` giving the integral points mass one, the indicator `f` of the
hyperspecial Lie lattice (`hyperspecialLattice`) and any real frame `e`. It
asserts an unramified `StableLieFamily` `U` for which, for every measure system
`m` and every rational regular `X` whose transported orbit is the parameter
`b`, the positive stable value `(U.withMeasures m).positiveStable b` equals
`positiveSum D f` for every measure family `D` at `X`. This is the
identification of the stable value at the full Levi pair, a sum over the
rational classes of discriminant-weighted orbital integrals
(`lieDiscriminantFactor` in `weightedLieIntegral` of
[HyperspecialUnit](../Weighted/HyperspecialUnit.md)),
with the stable orbital integral of the source. Both sides are taken with the
positive normalization, so they agree for all choices of centralizer measures.
The chamber hypothesis is needed. A stable Lie family at the full Levi subset
carries the action `σ` to the pinned ambient group, where it must preserve the
chosen simple roots (`RationalKostant.Compatible` and `PreservesPinning.based`).
Without a rational chamber the ordinary action need not do so: for split
$\mathrm{SL}_2$ with the maximal torus of norm-one elements of the unramified
quadratic extension, Frobenius acts on the characters by $-1$ and exchanges
the two roots, and no such family exists. Under `A.RationalChamber` the
ordinary action is the star action, which preserves the simple roots. In the
application the hypothesis is supplied by `T.chamber₁` and
`T.chamber₂`.

`MatchedPositiveStatement` asserts, for measure families `D` at a regular `X`
and `E` at `T.toLeviTriple.lieMap X` matched by `LeviTriple.MatchedMeasures`,
and for all indices `i` and `k`: the discriminant factor of `D.point i` is
positive and equals that of `E.point k`, and the positive parts of the two
stabilizers have the same mass, which is finite and positive. The
discriminants are equal in absolute value because the roots of the second
group are the roots of the first multiplied by $p$-units, and stable conjugates
have the same discriminant. The positive part of a torus is the pro-$p$
subgroup $T(F)_{0+}$ of its maximal bounded subgroup; it is open and compact,
so its mass is finite and positive. The statement keeps the rank-uniform
scope of the target, with no condition on the ramification index of $F$, so
the exponential need not converge on the whole of the Lie lattice
$\mathfrak t(F)_{0+}$: for $F = \mathbb Q_p(\zeta_p)$ and $x = \zeta_p - 1$ the
terms $x^{p^k}/p^k!$ do not tend to zero. The matching of measures
(`LeviTriple.MatchedMeasures`, with `ExponentialMeasures` of
[TripleTransfer](TripleTransfer.md), after Waldspurger §3.10) compares group
and Lie measures only on sufficiently small neighbourhoods. The comparison of
the whole positive masses therefore needs a further argument, for instance:
clear the denominators of `T.j`, which are prime to $p$, to obtain an isogeny
of the two centralizer tori of degree prime to $p$; such an isogeny maps the
pro-$p$ subgroup $T_A(F)_{0+}$ isomorphically onto $T_B(F)_{0+}$; and compare
the transported Haar measures on a small neighbourhood of the identity, where
`ExponentialMeasures` applies.

`UnitRealizationReductionStatement` is the implication from the four
statements to `UnitRealizationStatement`.

## How the steps fit

With `M`, `U` and `W` from the second and third steps, the paired measures of
`pairedLocalMeasures` ([PairedLocalMeasures](../Weighted/PairedLocalMeasures.md))
give measure systems `m` and `k` with `PairedAt` at every pair of
corresponding parameters. `PairedAt.positiveStable` shows that the positive
stable values are one positive multiple of the stable values, the same for
both families. `FullLeviIdentity` identifies the stable values of the two
families at paired parameters, hence their positive stable values. The third
step turns these into positive sums, and the fourth step cancels the common
discriminant factor and positive mass. What remains is the equality of the
unnormalized sums that `LeviTriple.SumsMatch` asks for.
