# Unique Weyl translation on the twisted regular locus

`Langlands.Ngo.toralTwistTorsor` proves
[`ToralTwistTorsorStatement`](ToralTwistTorsor.md). Let $k$ be a field and
$P$ a finite reduced based root datum on finite free lattices with base $b$.
Assume `GoodCharacteristic k b`. For any scheme $S$ over $k$, any twist
`A` and twisted Weyl group `W` as in the statement, let $x,y$ be lifts
on a test scheme $T$ over $S$ with the same image in the regular open of
the quotient. There is a unique section $w$ of `W` over $T$ with $w x=y$.

This is the simple transitivity assertion in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010), §1.3.3, p. 11,
applied also to the pullback in §1.4, p. 13, before (1.4.2). The Lean
statement allows an arbitrary discrete group acting by root datum
automorphisms and an étale torsor under that group. It takes the twisted
schemes, their charts and the action as given. The local existence of lifts
under the geometric hypotheses on the cover is a separate result,
`ToralTwist.locally_lifts`.

## Computation in a frame

Write $U\to V$ for the split regular cover. The input from
[`toralRegularTorsorGraph`](ToralRegularTorsorProof.md) is the coproduct
decomposition of $U\times_V U$ by the graphs
$u\mapsto (i u,u)$ for split Weyl elements $i$.
`ToralTwist.Weyl.simplyTransitive_of_graph` carries out the rest of the
argument using just this decomposition.

Choose a frame over $T$. The two charts for the cover and the description
`regular_chart` identify the projections of the two lifts to the split
Cartan with maps into $U$ having equal composites to $V$. Here the proof
factors through the open immersions and cancels the immersion of $V$
into the split quotient. Take these maps in the order $(y,x)$ to obtain
$p:T\to U\times_V U$.

The action of a constant label $i$ takes $x$ to $y$ exactly when $p$
factors through the graph of $i$. Indeed, `chart_action_iff` projects the
chart identity to the split Cartan. The morphism `toralSpaceTransport`
for $i$ has underlying map `toralTranslate`, since both pull back
functions by `toralAction` of $i^{-1}$. The projection to $S$ is fixed.
The lemma `graph_iff` checks the two projections of the graph, using the
open immersion of $U$ to compare maps into $U$. The same criterion holds
after any restriction of the test scheme.

Finite coproducts of schemes are stable under pullback. Pulling the graphs
back along $p$ thus decomposes $T$ into summands. On the summand indexed
by $i$, take the constant section $i$ of the split Weyl group. The
coproduct property assembles these into a section $v$ on $T$, allowing
different values on different summands. The chart sends $v$ to a
translation taking $x$ to $y$ by the graph criterion on each summand.
For uniqueness, express any other translation in the chart and pull back
the summands of the constant group along its section. Wherever this
section is constant with label $i$, the criterion forces $p$ to factor
through the graph of $i$, so $v$ has the same restriction. These
restrictions determine the whole section.

## Descent

Pull a trivializing étale cover of $S$ back to $T$. On a common refinement
of two members of the cover, both restricted sections take the restricted
$x$ to the restricted $y$ by naturality. Uniqueness in either pulled-back
frame gives their equality. The lemma
[`SubgroupFunctor.effectiveEpiFamily_etaleCover`](../GroupScheme/SubgroupFunctor/EtaleLocality.md)
therefore gives descent of the maps to the twisted group scheme. The
structure map to $S$, the translation identity and uniqueness can all be
checked after restriction to the same cover.
