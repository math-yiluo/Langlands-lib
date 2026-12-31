# Comparing the two ordinary characters on the Laurent unit test

`Langlands.Endoscopy.LieTrace.NgoConjugateUnweightedStatement` is a sufficient
realization hypothesis for the Laurent step of
[OrdinaryUnitReduction](OrdinaryUnitReduction.md). On the same positive torus
class in compatible coordinates, Ngô's coefficient is $\kappa(\nu)$ and the
ordinary diagram coefficient is $\kappa(\nu)^{-1}$. The new statement uses
`fun i => conj (Y.character c.val i)` as the ambient weight in
`OrdinaryPair.MatchesSums`. The diagram still has character `d.unitCharacter`.
The proof of `NgoConjugateUnweightedStatement.laurent` recovers precisely
`StandardDiagram.UnweightedLaurentInput` for this diagram, assuming the
realization and `Langlands.Ngo.OrdinaryStatement`.

## Which class is being evaluated?

Write $K$ for the Laurent field and $L$ for an identified separable closure.
Take the ambient base point $\gamma_0$ to be the Kostant section at the
transferred parameter. In [Ordinary](../../Ngo/Ordinary.md), `P.ambient.point`
specifies this section through the differential of the model comparison.
`P.ambient.normalized`, `coordinates` and `inclusion` relate the cameral
evaluation, the generic centralizer $J$ and its actual embedding in the group.
On the diagram side `LocalLieFamily.represents` places `U.y b` in the
Kostant cell for the chosen root maps (`RationalPinned.Represents`).
For the following identification one must match the sections, for example by
matching the pinned Kostant data and their points, allowing rational
conjugacy. One must also identify the group actions and the stabilizer
embeddings over the identified fields.

* For $\gamma=\operatorname{Ad}(b)\gamma_0$, `StableOrbit.invariant`
  takes the class of `transporterCocycle`, with value $b^{-1}\sigma(b)$
  in the geometric stabilizer of $\gamma_0$. In `Ngo.lieOrbitWeight`,
  `LocalDuality.orbitWeight` applies `mapContinuousH1` along $e^{-1}$,
  where $e$ is `coefficientStabilizerEquiv`. By
  `coefficientStabilizerEquiv_val`, the underlying group element of $e(t)$
  is the point $t$ followed by `centralizer.hom`, the stabilizer fibre
  inclusion and the canonical projection along the identity base change.
  This is the inclusion `ReductiveLieOrbit.centralizerMap`.
* `GeometricLie.classInvariant` takes the same `invariant` of its chosen
  transporter and applies `mapContinuousH1` along
  $f=$ `GeometricLie.centralizerEquiv`. Its inverse
  `centralizerPoints` is postcomposition with `A.j`, restricted to the
  adjoint stabilizer by `A.hj`. Thus the forward maps to compare are $e$
  and $f^{-1}$. Both class maps read the cocycle back through an inclusion.

More precisely, use one Galois group after transport. Let $\phi$ and $\psi$
be equivariant isomorphisms of geometric ambient groups and torus points
respectively, with $\phi(e(t))=f^{-1}(\psi(t))$ in the second group.
`GeometricLie.class_of_compatible_transporters` proves that if the second
transporter is $c=r\phi(b)a$ with $r$ rational and $a$ in the second
geometric stabilizer, then

$$
 \psi_* (e^{-1})_* [b^{-1}\sigma(b)] = f_* [c^{-1}\sigma(c)] .
$$

The proof expands the right cocycle to
$a^{-1}\phi(b^{-1}\sigma(b))\sigma(a)$ and uses $f(a)$ as the change of
cochain. For matched base points the transporter condition follows for
corresponding rational orbits by taking $r$ to carry one endpoint to the
other. If the base point is conjugated by a rational $s$, include
$\operatorname{Ad}(s)$ in the group identification and transport the
stabilizer accordingly. More generally, changing the base to
$\operatorname{Ad}(u)\gamma_0$ rational with $u$ only geometric changes
the transporter to $bu^{-1}$ at the same endpoint. Bringing the new
centralizer back by $\operatorname{Ad}(u^{-1})$ gives
$b^{-1}\sigma(b)(u^{-1}\sigma(u))^{-1}$. This identification is equivariant
on the torus by commutativity. The class is translated by the inverse
base class, so a change to a different rational orbit requires a separate
comparison.

The equalities of fields, based data, parameters and models in the
realization statement alone do not establish this compatibility. In
particular a bijection in `MatchesUnits` is existential. The formula above
describes the map on the same geometric orbits under explicit identifications.
The inverse translate $g^{-1}\cdot\gamma$ used in the integral is a function
on the **left quotient** by the rational stabilizer of the endpoint. It has
no effect on the class of $b$.

## Coordinates and evaluation

`P.Lift` frames a lift on the endoscopic side. `P.ambientFrame` transfers
it with the same split Cartan point. In `OrdinaryPair.HasCharacter`,
`IsKappaCharacter` specifies a fixed dual point $\xi$ with
$\xi(L_{\rm cochar}\nu)=P.d.\kappa(\nu)$ in such a chart and character
$\chi$ given by `HasTorusValue`. Write $\delta$ for a map satisfying
`IsTorusClassMap`. By definition its evaluation against every fixed dual
point gives the same cup value. In particular, for $t\in H^1(K,J)$,

$$
  [L_{\rm cochar}\nu]=\delta(t)
  \quad\Longrightarrow\quad
  \chi(t)=\xi(L_{\rm cochar}\nu)=P.d.\kappa(\nu).
$$

Here brackets denote coinvariants and we forget the torsion subtype in
writing the equality. `HasCharacter.value_of_lift` uses `ordinarySource`
for the unique parameter and character, `ordinaryParameter` for the
coordinates in **any** such transferred chart, and `restrict_lift` to
evaluate the torsion restriction on a representative.

In `LocalLieFamily.OrdinaryChart`, `A.g` takes the base point **to** the
pinned Cartan point. This is a diagonalizing element, distinct in purpose
from $b$. `A.c` conjugates its centralizer to the pinned torus.
`A.characters` pulls back pinned characters and `A.cocharacters` uses the
dual coordinates preserving the pairing. `A.index` is `GeometricLie.ordinaryClass`,
the image of `classInvariant` under `A.d`, with the torsion subtype forgotten.
`A.hd` imposes the same cup convention. In identifying charts one needs
compatible cocharacters in addition to the equality of torus classes.
For example, if the cocharacter identification carries $L_{\rm cochar}$
to `A.cocharacters` and intertwines the two cup class maps under $\psi_*$,
then the same $\nu$ lifts both indices. `HasCharacter.compare_chart` takes
the two lift equalities explicitly, together with equality of the based
parameters and `A.Evaluates w d.unitCharacter`.

Indeed `PointedDatum.unitCharacter` is $\nu\mapsto d.\kappa(\nu)^{-1}$.
`Evaluates` asks for a fixed dual point $\eta$ with $w=$ `A.character η`
and $\eta^{-1}(A.\mathrm{cocharacters}\,\nu)=d.\kappa(\nu)^{-1}$.
`A.character η` uses `classWeight` with $\eta^{-1}$ on the positive
index. The two occurrences specify the same evaluation. Hence for the
diagram class $i$ and the corresponding source class $t$,

$$
 w(i)=\eta^{-1}(A.\mathrm{cocharacters}\,\nu)
     =\chi(t)^{-1},\qquad \overline{w(i)}=\chi(t)
$$

as complex numbers. Lean applies `GeometricLie.classWeight_of_lift` and
uses finiteness of torus $H^1$ from `torusDuality` to see that $\chi(t)$
is a root of unity. This needs no unitarity on the entire lattice.
`PointedDatum.chart_evaluates` preserves these weights under compatible
changes of the regular endoscopic lift. `PointedDatum.laurentData_spec`
supplies good quasi-split data under its hypotheses. Identifying the
source orbits, charts and measures remains additional geometry.

## Scope and the unit identity

The statement retains the quantifiers of `NgoUnweightedStatement` in
`OrdinaryUnitReduction.lean`, including the finite discrete group, based
datum, pointed datum without an ellipticity assumption, characteristic-zero
local field $F$, unramified quotient, rank bound, `WaldspurgerGood` and
`GoodCharacteristic`. For each choice of real coordinates and good local
data $X$ it asks for one good $Y$ over the Laurent field of the residue
field of $F$. For **every** integral regular parameter there it asks for
an ordinary pair with the specified residue and Laurent fields, based
datum, $\kappa$ and ambient and endoscopic models, with the following
comparison.

`MatchesSums` uses matching Haar measures on the centralizers, a source
character as above, a geometric disc frame and a complementary half with
nonzero resultant. Write $r$ for its order and $q$ for the residue
cardinality. With a common $z>0$ and some $m\in\mathbb N$,
`MatchesKappaClasses` uses `MatchesUnits` with
$\overline{w(i)}$ equal to `lieOrbitWeight` on the corresponding class,
absolute discriminant $q^{-(m+2r)}$ and diagram unit integral equal to
$z$ times the source integral. `MatchesStableClasses` keeps all weights
one, absolute discriminant $q^{-m}$ and the same scale. Both comparisons
still require class bijections and the individual integral equalities.
There is no permutation by inversion of the class group here.

`OrdinaryPair.MatchesSums.unweighted_of_conj` first applies
`MatchesSums.unweighted` to this comparison and `P.Comparison`.
The factor $q^r$ on the stable side of Ngô's identity combines with
$q^{-(m+2r)/2}$ to give $q^{-m/2}$. Now conjugate the resulting equality.
`conj_orbitalIntegral_unitTest` commutes conjugation with integration
and checks on quotient representatives that the indicator is zero or one.
`LieSumData.conj_unweightedValue` distributes conjugation over the finite
sum, fixing the real discriminant factors and these integrals. Conjugation
therefore restores $w$ and fixes the stable sum. Applying this argument
parameter by parameter proves `.laurent`, so the resulting data can be
used directly by `StandardDiagram.LocalData.unweighted_of_laurent_univ`
under its other hypotheses. The realization itself is a proposition here.
This argument neither derives `NgoUnweightedStatement` nor needs a change
to `ordinaryUnit_of_realization` or to the ordinary transfer target.

## A class of order three

The torus calculation is formalized in
[`Weighted.unramifiedCubic`](../Weighted/UnramifiedCubicProof.md).
Here is its application on paper to an integral Kostant orbit. Take
$K=k((u))$ for $k$ finite of sufficiently large characteristic, in
particular greater than three, and $E=k_3((u))$ for the cubic extension
of constants. Let $W=\operatorname{Res}_{E/K}\mathbb G_m$ act by
multiplication on $E$ and let $T=\ker(N_{E/K})$. In embedding order given
by arithmetic Frobenius $\mathrm{Fr}$ take $\nu=e_0$ for $W$ and
$x=\mathrm{Fr}\nu-\nu=(-1,1,0)$ for $T$. For a uniformizer $\pi$
put $b=\nu(\pi)$. Then $z_\sigma=b^{-1}\sigma(b)$ lies in $T$,
$z_{\mathrm{Fr}}=x(\pi)$ and the cup class is $[x]$, a generator of the
coinvariants of order three. In particular
$z_{\mathrm{Fr}^{-1}}=(-\mathrm{Fr}^{-1}x)(\pi)$ by the cocycle law.
Evaluating at inverse Frobenius does not change the cup normalization.
For $\zeta$ a primitive cube root, the class of
$\operatorname{diag}(1,\zeta,\zeta^2)$ modulo scalars gives a fixed dual
point with $\kappa(x)=\zeta$. Cyclic permutation changes this diagonal by
a scalar. No coroot of split $\mathrm{SL}_3$ is killed by $\kappa$, giving
the toral endoscopic case with the cyclic action.

Choose nonzero $\alpha\in k_3$ of trace zero. It has degree three since
the trace on $k$ is multiplication by three. Its conjugates are distinct,
and their sum is zero. Take the split $\mathfrak{sl}_3$ Kostant point
$\gamma_0$ for this characteristic polynomial, for example in companion
coordinates. It is integral with regular semisimple reduction. Under the
identification with multiplication by $\alpha$, the standard lattice is
a fractional ideal of $\mathcal O_K[\alpha]=\mathcal O_E$, hence can be
identified with $\mathcal O_E$. The centralizer in $\mathrm{GL}_3$ is $W$,
and in $\mathrm{SL}_3$ it is $T$. Use the same ordering of the eigenlines
in the two charts.

As $\det b=\pi$, choose $R\in\mathrm{GL}_3(K)$ with determinant $\pi^{-1}$.
Then $Rb\in\mathrm{SL}_3(L)$ transports $\gamma_0$ to the rational point
$\gamma=\operatorname{Ad}(R)\gamma_0$ and has cocycle $z$. On this very
class the source weight is $\zeta$ and the diagram weight is
$\zeta^{-1}=\zeta^2$. In fact the unit integral vanishes. If
$g^{-1}\gamma g$ were integral for $g\in\mathrm{SL}_3(K)$,
$R^{-1}g\mathcal O_K^3$ would be stable under $\alpha$ and thus a
fractional $\mathcal O_E$-ideal. Its determinant valuation relative to
$\mathcal O_E$ would be a multiple of three, whereas
$v(\det(R^{-1}g))=1$. This example detects the separate coefficient
equality in `MatchesUnits` even when the product with the integral vanishes.
It does not refute the existential `NgoUnweightedStatement`.

## Sources and provenance

The comparison is derived from the two conventions and reality of the
lattice tests. The cited transfer formulas motivate the normalization.
They do not assert the existence of the Lean realization data.

* Ngô, *Le lemme fondamental pour les algèbres de Lie*,
  `ngo-2010-fundamental-lemma-published`, SHA-256
  `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
  See §1.5.1 p. 14 for the transporter from the Kostant point, §1.6.3
  pp. 15–16 and Definition 1.7.1 p. 16 for the positive pairing, §1.9.3
  p. 20 for the transferred lift, §1.10.3 p. 21 and §§1.11.1–3
  pp. 21–22 for the resultant, unit identity and discriminants.
* Waldspurger, *L'endoscopie tordue n'est pas si tordue, intégrales orbitales*,
  `waldspurger-endoscopie-tordue-2006-manuscript`, SHA-256
  `5d4b25c8b67140aad537efaba3fe509b842ea381c4c9d428f63560ac68a3daae`.
  See §1.6 pp. 12–13 for transfer, §4.7 p. 51 for normalization at
  integral points with regular ambient reduction and §4.9 p. 52 for the
  unramified hyperspecial tests and measures.
* Waldspurger, *Endoscopie et changement de caractéristique*,
  `waldspurger-endoscopie-changement-caracteristique-preprint`, SHA-256
  `17e707c396eeab61417f72e2b936ec7ab91a572c03284937c11a558c759d695b`.
  In §6.5 (1) pp. 57–58 the relative label uses $h\sigma(h)^{-1}$ for
  the element carrying the point back. With $h=b^{-1}$ this is
  $b^{-1}\sigma(b)$. The inverse in §8.4 (1) p. 69 is in the evaluation
  $s_y(\delta(X)^{-1})$ with $\Delta_{IV}$ omitted. This explains the
  inverse **variation** of the coefficient. See also
  [OrdinaryVariation](../Weighted/OrdinaryVariation.md) for the role of
  the base factor. No absolute transfer factor comparison is assumed to
  follow from variation alone.
