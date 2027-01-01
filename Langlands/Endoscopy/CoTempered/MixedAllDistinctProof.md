# Reusing the two marked principal charts

`MixedAllDistinct.allDistinct` proves [AllDistinctStatement](MixedAllDistinct.md).
The two marked positive factors come from the comparison of the smaller
hatted parameter and its positive summand in AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§7.6, Lemma 7.6.2, p. 135. The reuse of charts at other component labels is
an internal consequence of the packet table and alignment hypotheses.

## Recovering both keys

Write $M(x)$ for the multiset of blocks of the actual twisted key $x$ in
the table $B$. For an ordered pair with source $x$ and target $y$, the
local predicate `Linked` records the equations

$$
x.G = y.G,\qquad M(x) = \operatorname{map}(\mathtt{I.flip}, M(y)).
$$

The positive and negative fields of `MixedAllAlign.Aligned` give these
equations with the same permutation. Thus they hold for every `Used`
pair. They also hold for the marked positive pairs at $0$ and $s_1$,
whose labels `Used` excludes. This lets the proof compare a negative
occurrence with a marked positive one even when the two sides use
different twists.

Suppose `Same B x x'` for two linked pairs $(x,y)$ and $(x',y')$.
The equal source multisets give equal Weil trace sums, including
multiplicities. With the common group kind, the compatible coordinates
of the tensor catalog and the presentations from the local system,
`BlockModels.group_eq` gives $x.G=x'.G$. The linked equations now give
$y.G=y'.G$. They also identify the images of $M(y)$ and $M(y')$ under
the flip, so `Multiset.map_injective` gives $M(y)=M(y')$.

`PacketTable.semisimpleParameters_of_key` uses the Weil group
identification at `c.key` to obtain complete reducibility throughout the
table. With this and the presentations, `PacketTable.key_eq_of_blocks`
applies twice, giving $x=x'$ and $y=y'$. At each common index the block
presentations give equal traces on the full Arthur source, so the
semisimple character criterion identifies the parameter classes.

## Reusing the hatted families

For a `Used` pair, the proof tests `Same` against the two marked sources
in turn. A match identifies both keys, so the corresponding `ToGL` and
`Charted` hypotheses apply directly. `HattedDegreesStatement` uses the
negative singleton `A.facts.minus` to give both target degrees.

* At $0$, `T.move 0 = 0` gives the degree of the whole family `Y.X`.
  Its exceptional index is `Y.k.castSucc`.
* At $s_1$, `T.move s₁ = P.p.component P.p.flipAll` gives the degree
  after dropping the last GL occurrence. The remaining family
  `fun j : Fin Y.m => Y.X j.castSucc` has exceptional index `Y.k`.
  Injectivity of `Fin.castSucc` carries inequality with this index to
  the inequality needed by `Y.temp`.

Both families inherit positive dimensions from `MixedMarkedSplit.Hatted`
and parity `Y.ε` from `Y.parity` after rewriting the lift of the row
context. The exceptional block is the same in both families, so the
given shape witness completes the mixed alternative of `MixedAllCharts.Side`.
If neither source matches, the pair satisfies `Other` and the remaining
`Side` hypothesis applies.
