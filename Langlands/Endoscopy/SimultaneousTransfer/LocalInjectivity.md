# Injectivity of the product of the local transfers

`Langlands.Endoscopy.SimultaneousTransfer.localInjectivity` proves the
conditional `LocalInjectivityStatement` of [LocalImage](LocalImage.md).
This is the injectivity half of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, Proposition I.4.11(i), p. 96
(`moeglin-waldspurger-2016-twisted-stabilization-1`), in the local
coordinates of [the local diagram](LocalDiagram.md). The proof follows the
argument of I.4.12, pp. 96–98: the transfer is compatible with the
filtration by Levi subspaces (pp. 96–97), and the cuspidal part is
injective because a cuspidal class whose transfer vanishes has vanishing
elliptic orbital integrals (p. 98, deduced there from (4) of I.4.12).

## Setting

Fix a nonarchimedean local field $F$ of characteristic zero, row laws,
a compatible local family $Z$, a grading $A$, individual transfer
existence `low` on the proper pairs and `top` on the elliptic data. Let
$D$ be the diagram `Z.diagram`, $L$ the layers `Z.layers` for $A$ and
`low`, and $m$ the rows `Z.rows`. The hypotheses are the source grading
property `L.SourceGrading`, detection on the invariant proper Levi
cuspidal pieces `L.ProperDetection`, and the inversion hypothesis
`D.EllipticInversion m`. The goal is injectivity of
$T$ = `Z.transfer`, the product of the individual transfers in the fixed
Haar coordinates.

## The proof

1. *Row equations.* `LocalFamily.transfers` shows that $T$ satisfies the
   row equations `D.Transfers m T`, coordinatewise from the individual
   transfers.
2. *Row comparison.* `localRowComparison`
   (`LocalRowComparisonStatement`) applied to the compatible family, the
   grading and the proper transfers gives `L.RowComparison m`. Its three
   clauses compare each elliptic row with itself under the symmetries of
   its coordinate; at each proper pair, supply rows realized by the
   chosen proper transfer and compare every elliptic row restricting to
   that pair with them along the constant term; and give the empty
   restriction at each irrelevant occurrence.
3. *Extended transfer.* Coverage of the local diagram
   (`LocalFamily.covers`), the row comparison and the row equations are
   the hypotheses of `comparisonFromRows`. It gives a linear map $U$ to
   the families indexed by all pairs with `L.Comparison T U`: forgetting
   the proper coordinates of $Ux$ gives $Tx$; the coordinate of $Ux$ at
   a proper pair is the chosen proper transfer of the constant term of
   $x$; every coordinate is invariant under the symmetries of its pair;
   each relevant restriction of a coordinate of $Tx$ is the coordinate
   of $Ux$ at the corresponding pair; and each irrelevant restriction of
   a coordinate of $Tx$ vanishes. In the source, $U$ is the transfer
   map (4) of I.4.11, whose image lies in the space of families
   satisfying conditions (1)–(3) of I.4.11. The additional restriction
   identity in the conclusion of `comparisonFromRows` is not used.
4. *Cuspidal kernel.* `ellipticDetection` applied to the inversion
   hypothesis and the row equations shows that a cuspidal class $x$ with
   $Tx = 0$ is zero.
5. *Filtration.* `filteredInjectivity` combines coverage, the source
   grading, proper detection, the comparison $U$ and the cuspidal
   detection of step 4. A class $x$ with $Tx=0$ has $Ux=0$ by
   injectivity of the projection; descending through the degrees of the
   grading, proper detection kills every proper constant term of $x$,
   so $x$ is cuspidal and step 4 gives $x=0$.

## Scope

The theorem is conditional, like its statement: the source grading,
proper detection, inversion, compatibility and the existence of the
individual transfers are hypotheses. The proof uses no assumption on the
image of $T$.
