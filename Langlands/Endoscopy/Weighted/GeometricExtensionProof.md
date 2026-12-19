# Proof of the passage to the geometric orbital dual

`Langlands.Endoscopy.Weighted.Unramified.geometricExtension` proves
[`GeometricExtensionStatement`](GeometricExtension.md). The argument is
the one of C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1 (2016), II.4.5(3), II.4.7(2)–(6) and II.4.8,
pp. 305–309 (`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`),
carried out on the linear data of the statement.

The module first proves `geometricExtension_of`, which derives the
statement from four propositions:

- `RegularBridgeStatement` (the second half of `RegularSumsStatement`),
  which turns `OnRegular` into the equality of the endoscopic and
  transferred forms on every regular distribution $B.\mathrm{eval}(j)$;
- `RegularComparisonStatement` (the last part of
  `EquisingularComparisonStatement`), the comparison on one pair of local
  duals;
- `WeightedShiftStatement`, the ordinary and stable central shift
  expansions;
- `LogGermRigidityStatement`, radial uniqueness and separation of
  constants on the source torus.

It also uses the Library theorems `OrbitalGerm.orbitalGerm` (transfer of
local duals) and `LogGerm.twistPullback` (pullback along the integral
matrix). The theorem `geometricExtension` then applies
`geometricExtension_of` to the Library proofs of the four propositions:
`regularBridge` from [`RegularComparisonProof`](RegularComparisonProof.md),
`regularComparison` from
[`EquisingularComparisonProof`](EquisingularComparisonProof.md),
`weightedShift` from [`WeightedShiftProof`](WeightedShiftProof.md) and
`LogGerm.logGermRigidity` from
[`LogGermRigidityProof`](LogGermRigidityProof.md).

Fix a datum $P$ with matching $h$, test transfer $T$ and its transpose
$T^*$ on distributions, and a family of supports `L : GermSupports P`.
Write $r^{\mathcal E}$ for `P.endoscopic` and $r\circ T^*$ for
`P.transferred`.

## Transfer of support

`GermSupports.map_le` proves that $T^*$ maps `geometric P.B L.stable`
into `geometric P.A L.source`. By `Submodule.map_iSup` the image of the
supremum is the supremum of the images, so it suffices to treat one class
$c$. The transfer germ part of `orbitalGerm` applies to the filters of
$c$: the source local quotient is finite dimensional (`source_finite`),
the rows are near (`nearby`), and the matching locus detects the stable
local quotient (`detects`). It gives
$T^*(\texttt{geometricAt}\ B\ (\texttt{stable}\ c))\subseteq
\texttt{geometricAt}\ A\ (\texttt{source}\ c)$, and the latter is below
the supremum. No regular identity is used here.

## Equality on the equisingular sum (MW II.4.5(3))

`GermSupports.eq_of_regular` assumes the regular identity
$r^{\mathcal E}(B.\mathrm{eval}(j))=r(T^*B.\mathrm{eval}(j))$ for every
regular index $j$ of $h$. Both sides are linear forms, so the set of
distributions where they agree is a subspace and
`Submodule.iSup_induction` reduces the claim to one local dual
`geometricAt B (L.stable c)` with `equi c`. For such a class,
`local_germs` gives a `LocalComparison` $H$ that expands the ordinary form
and the auxiliary lifts and whose proper Levi germs vanish. The vanishing
corollary of `RegularComparisonStatement`, applied with the elliptic
lifts `P.D.inducedElliptic`, the roots `P.root`, the weights
`P.D.coefficient`, the regular identity and the finiteness, row and
detection hypotheses of the class, gives
$r^{\mathcal E}(\tau)=r(T^*\tau)$ for every $\tau$ in that local dual.

In `geometricExtension_of` the regular identity comes from `OnRegular`
through `RegularBridgeStatement`.

## The two expansions (MW II.4.7)

`Deformations.expansions` takes $\delta$ in the stable geometric sum. Write
$\xi$ for `torusMap U.D` and $d,d'$ for `coordinateRadius` on the source
and target tori. `twistPullback`, applied to `U.roots`, shows that $d$
and $d'$ are radii and that an expansion of $f$ on the target torus with
constant $c$ pulls back to an expansion of $f\circ\xi$ with the same
constant.

- Endoscopic side. Every node of the tower has `ShiftData` for $\delta$
  (`U.auxiliary`), so the stable part of `WeightedShiftStatement`, applied
  on the target torus with root set $S'$ and radius $d'$, expands
  $b\mapsto r^{\mathcal E}(b\,\delta)$ with constant
  $r^{\mathcal E}(\delta)$. Pulling back along $\xi$ gives the expansion of
  `U.left δ`, which is $a\mapsto r^{\mathcal E}(\xi(a)\delta)$. This is
  II.4.7(4) with (5) and (6).
- Transferred side. By transfer of support and `U.covers`, $T^*\delta$ lies
  in the span of the orbital generators of the ordinary descent diagram.
  The ordinary part of `WeightedShiftStatement`, applied to `U.ordinary`,
  expands $a\mapsto r(a\,T^*\delta)$, which is `U.right δ`, with constant
  $r(T^*\delta)$. This is II.4.7(2).

Neither expansion uses `OnRegular`.

## General position and the unshifted equality (MW II.4.8)

`Deformations.identity` assumes the regular identity of the datum. For
$a$ near one with $\alpha(a)\ne1$ for all $\alpha\in S$, the field
`U.generic` puts $\xi(a)\delta$ in the equisingular sum and gives
$T^*(\xi(a)\delta)=a\,T^*\delta$. Hence
$$
r^{\mathcal E}(\xi(a)\delta)=r(T^*(\xi(a)\delta))=r(a\,T^*\delta)
$$
by the equisingular equality, which is the generic equality of
`U.left δ` and `U.right δ`.

The last clause of `twistPullback` compares the constants. Its inputs are
the target expansion of the endoscopic side, the source expansion of the
transferred side, the generic equality just proved, and two properties of
the source torus from `LogGermRigidityStatement`. Radial uniqueness, with
the bound $d\le 1\cdot d$, gives `UniqueModuloError U.S d`. Constant
separation needs $p>5$, which is the first clause of `TwistRoots`, and
`SmallRootCoordinates U.S`, which is `U.small`. The conclusion is
$r^{\mathcal E}(\delta)=r(T^*\delta)$. As in II.4.8 the constants are
compared through uniqueness of the expansion, and no logarithm is
evaluated at the identity.

## Assembly

`geometricExtension_of` proves the three conjuncts.
`EquisingularExtensionStatement` combines `map_le` with
`eq_of_regular`. `GeometricExpansionsStatement` is
`Deformations.expansions`. `WeightedIdentityStatement` is
`Deformations.identity`. In the first and third conjuncts the regular
identity for the datum $p\,i$ is the specialization of `OnRegular p` by
`RegularBridgeStatement`.
