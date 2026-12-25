# Cuspidal image of the local transfer

`Langlands.Endoscopy.SimultaneousTransfer.localCuspidal` proves
`LocalCuspidalStatement` of [LocalImage](LocalImage.md). This is the
cuspidal part of Mœglin and Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, Proposition I.4.11(i) for a nonarchimedean
field, whose proof is given in I.4.12, pp. 95–101
(`moeglin-waldspurger-2016-twisted-stabilization-1`).

## The statement

Fix a nonarchimedean local field $F$ of characteristic zero, `RowLaws`,
and a [local family](LocalDiagram.md) $Z$ over $F$ satisfying
`LocalFamily.Compatible`, with a `Grading` $A$, individual transfer on
the proper pairs (`LowerExists`) and individual transfer on the elliptic
coordinates (`TopExists`). Let $D$ be the diagram of $Z$ in the fixed
Haar coordinates, $m$ its normalized rows and $T$ the product
`LocalFamily.transfer` of the individual transfers. Assume the local
comparison `D.LocalComparison m π` of [Elliptic](Elliptic.md) for some
topological space $\Omega$ and partial class map $\pi$. The statement
asserts

$$
T(D.\mathrm{cuspidal}) = D.\mathrm{cuspidalTarget},
$$

where `D.cuspidal` is the intersection of the kernels of all source
constant terms and `D.cuspidalTarget` is the product over the elliptic
indices $e$ of the stable cuspidal classes (both kinds of restriction
vanish) that are fixed by the automorphisms of the top coordinate.

## The Lean proof

Put $L$ = `Z.layers laws.toDescentLaws A low`, the layers whose proper
transfers are the chosen individual transfers on the proper pairs.

1. **Row identities of $T$.** `LocalFamily.transfers` says that $T$
   satisfies the row equations `D.Transfers m T`, coordinate by
   coordinate.
2. **Extended comparison.** `localRowComparison` (the proof of
   `LocalRowComparisonStatement`) gives `L.RowComparison m`: the top,
   relevant and irrelevant orbital row identities of the family.
   The diagram is covered (`LocalFamily.covers`). Then
   `comparisonFromRows` produces an extended map $U$ with
   `L.Comparison T U`: forgetting the Levi coordinates of $U$ gives $T$,
   each proper coordinate of $U$ is the transfer of the corresponding
   source constant term, every coordinate of $U$ is fixed by its
   automorphisms, the restriction of $T_e$ along a relevant occurrence is
   the coordinate of $U$ at that pair, and every irrelevant restriction of
   $T_e$ vanishes. The additional identities for changes of
   identification that `comparisonFromRows` also returns are not used.
3. **Lifting of stable cuspidal families.** `cuspidalGluing`, applied to
   the local comparison hypothesis, the stable determination
   `LocalFamily.determination` of each elliptic coordinate and the row
   identities of $T$, gives
   $D.\mathrm{cuspidalTarget} \subseteq T(D.\mathrm{cuspidal})$: the
   compactly supported local solutions are glued into one cuspidal test
   matching all regular rows, and determination identifies its transfer
   with the given family.
4. **Equality.** `filteredCuspidal` takes `L.Comparison T U` and this
   inclusion and returns the equality. Its forward inclusion is the
   computation from the comparison: for a cuspidal class $x$ every proper
   constant term vanishes, so each relevant restriction of $(Tx)_e$ is a
   transfer of $0$, each irrelevant restriction vanishes, and $(Tx)_e$ is
   the top coordinate of $Ux$, hence fixed by the automorphisms.

The grading data $A$ only enters through the layers $L$, and no source
grading, target leading term, proper detection, proper lifting or
elliptic inversion hypothesis is used. In the source, the forward
inclusion is the remark on p. 96 that the image of the extended transfer
(4) lies in the space cut out by conditions (1)–(3) of I.4.11
(invariance, relevant restriction and irrelevant vanishing), "par
construction et d'après 2.6". The reverse inclusion is the surjectivity
in (3) of I.4.12, p. 97, which the source proves on pp. 100–101: a
partition of unity on the elliptic semisimple stable classes reduces it
to a local assertion near each semisimple elliptic point, proved there
by descent. Here the local solutions, their compact support and the
cutoff are the hypotheses of `D.LocalComparison`, and only the gluing
is carried out in the proof.
