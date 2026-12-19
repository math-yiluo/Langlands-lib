# Proof of the pinned comparison at the standard compact subgroup of GL

`Langlands.Endoscopy.Truncation.pinnedTransport` proves `PinnedTransportStatement`
from [`PinnedEquivariance`](PinnedEquivariance.md). Fix a number field $F$, a rank
$n$, an automorphism $e$ of the group scheme $\mathrm{GL}_n$ over $F$ satisfying
`IsPinned` and `ReversesBlocks`, and relative root reflection data $D$ for the
diagonal torus. Let $\Delta_0$ be the simple relative roots of the upper chamber,
selected by `upperCocharacter F n`. Write $\theta$ for `reverseCharacter F n`
(negated reversal of characters) and $w$ for `reverseParameter F n` (negated
reversal of the real cocharacter space). The compact subgroup is
`standardCompactPoints F n`, with the Iwasawa witness `isIwasawaCompact_upper` and
the torus restriction witness `bijective_restrictToTorus_upper`.

The proof uses three results proved elsewhere in the Library:
`pinnedCone : PinnedConeStatement` (module `PinnedConeProof`),
`pinnedHeight : PinnedHeightStatement` (module `PinnedHeightProof`) and
`equivariance : EquivarianceStatement` (module `EquivarianceProof`). The module also
records the two implications without them: `pinnedCompatibility_of_height` derives
`PinnedCompatibilityStatement` from `PinnedHeightStatement`, `pinnedEquivariance_of`
derives `PinnedEquivarianceStatement` from `EquivarianceStatement` and
`PinnedCompatibilityStatement`, and `pinnedTransport_of` combines them.

## Every set of simple roots is a block set

`simpleRelativeRoots_eq` identifies $\Delta_0$ with the range of
`simpleRootCharacter F`, the adjacent characters $e_a-e_{a+1}$ indexed by the
interior edges $a\in\{0,\dots,n-2\}$. For $J\subseteq\Delta_0$,
`exists_cuts_blockSimpleRoots` takes as cut set $s$ the edges $a$ whose character is
not in $J$. The block shape `shape s` has exactly these cuts
(`BlockShape.cuts_cutEquiv_symm`), so its uncut edges are those with characters in
$J$, and `blockSimpleRoots F (shape s)`, the image of the uncut edges under
`simpleRootCharacter F`, equals $J$.

## Standard subgroups are block subgroups

The standard subgroup functors of the upper chamber are represented by
`Standard.parabolicHom` and `Standard.unipotentHom`
(`Standard.isRepresentedBy_parabolicHom`, `Standard.isRepresentedBy_unipotentHom`),
so their ranges are `standardParabolic` and `standardUnipotent`. Because the
coordinates of `upperCocharacter F n` strictly decrease
(`upperCocharacter_strictAnti`), `standardParabolic_blockSimpleRoots` and
`standardUnipotent_blockSimpleRoots` identify these with the block subgroups. This
gives `range_parabolicHom_blockSimpleRoots` and
`range_unipotentHom_blockSimpleRoots`: for every block shape $B$, on all test
schemes,
$$
\operatorname{range} P\bigl[\mathrm{blockSimpleRoots}(B)\bigr]
 = \mathrm{blockShapeParabolic}(B),\qquad
\operatorname{range} N\bigl[\mathrm{blockSimpleRoots}(B)\bigr]
 = \mathrm{blockShapeUnipotent}(B).
$$

## Matching pairs

`matchesPair_reverseCharacter` proves `MatchesPair iD ν₀ e J (θ '' J)` for every
$J\subseteq\Delta_0$. Write $J$ as `blockSimpleRoots F (shape s)`. By
`reverseCharacter_blockSimpleRoots`, $\theta J$ is `blockSimpleRoots F (shape
(reflect s))`, the block set for the reversed cuts. After the two rewrites of the
previous section, the parabolic and radical fields of `MatchesPair` become the
fields `parabolic s` and `radical s` of `ReversesBlocks e`: the inverse image under
$e$ of the block parabolic (resp. block unipotent radical) for the reversed cuts is
the one for $s$.

## The geometric comparison

`pinnedCompatibility_of_height` builds the four fields of `Compatible` with
$\sigma=\theta$:

* `simple`: $\theta\Delta_0=\Delta_0$ is `reverseCharacter_simpleRelativeRoots`.
* `pairs`: `matchesPair_reverseCharacter` above, using `ReversesBlocks e`.
* `height_map`: $H_0(b x)=w\,H_0(x)$ for $b=$ `adelicPointsIso F e` is
  `height_pinned_standard`, which specializes `PinnedHeightStatement` to the
  standard compact. That compact is stable under $b$ by
  `adelicPointsIso_pinned_mem_standardCompactPoints`, using `IsPinned e`.
* `cone`: $\widehat\tau_{\theta J}(w v)=\widehat\tau_J(v)$ for $J\subseteq\Delta_0$
  is `tauHat_reverseParameter` applied to `pinnedCone`.

## The operator comparison

`pinnedEquivariance_of` applies `EquivarianceStatement` to the general linear group
with the reductivity witness `isConnectedReductive_generalLinear`, the diagonal
torus `isMaximalSplitTorus_diagonalTorus`, the generic cocharacter
`upperCocharacter_generic`, the data $D$ and the standard compact. Its first
component, evaluated at $e$, $\theta$ and $w$ with the compatibility just proved,
is `Equivariant ... (adelicPointsIso F e) (reverseParameter F n)`, which is the
assertion of `PinnedEquivarianceStatement`. The smoothness instance supplied by
`isConnectedReductive_generalLinear` provides the finite-type hypothesis on the
structure morphism. Thus for every multiplier and function as in `Equivariant`,
convergence holds, the arbitrary translate formula holds with the changed
parameter $w p$, and for a translate in the standard compact the formula
$\Lambda^p U\varphi=U\Lambda^{wp}\varphi$ and commutation at fixed parameters hold.

## Conventions

The conventions are those of [`PinnedEquivariance`](PinnedEquivariance.md): the
pinning of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, v3, §1.4, p. 18, with
trivial coefficient action; Arthur's truncation, *An introduction to the trace
formula*, §13, p. 68, (13.1); and the twisted action of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, II, X.5.1, p. 1204. The proof is a
specialization and introduces no new analytic input.
