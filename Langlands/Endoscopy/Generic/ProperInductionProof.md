# Generic induction over proper factorizations

`Langlands.Endoscopy.Generic.properInduction` proves
[`ProperInductionStatement`](ProperInduction.md) at its full universe
parameters. This is the finite-place implication of Theorem D.1.2 of Atobe,
Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets*, arXiv:2410.13504v3, p. 180, through the argument of
§D.3. The proof applies `genericInduction`, which proves
[`InductionStatement`](Induction.md), to the family of sets of packets
`A.packets` of the given `ProperPackets` $A$, and supplies its three
geometric and analytic hypotheses from the following theorems of the Library:

* `semisimple`, which proves [`SemisimpleStatement`](Semisimple.md);
* `factorization`, which proves [`FactorizationStatement`](Factorization.md);
* `germTest`, which proves [`GermTestStatement`](GermTest.md).

The cardinality hypothesis $1<|Q.I|$, the hypothesis `ECR2` and the
hypothesis `LowerStrong` for every proper realization are passed to
`genericInduction` unchanged. Its conclusion `SmoothConjecture w Q` is the
conclusion of the statement.

**Semisimple lifts.** Every element $a$ of the component group, in
particular every $a\neq1$, is the image of a semisimple element of the
centralizer of the parameter: this is `semisimple` applied to the parameter,
its component presentation $C$ and the algebraicity of the dual group.

**Existence of a realization.** Let $x$ be a proper semisimple element of the
centralizer. `factorization` gives a factorization $E$ of the parameter at
$x$ (its description of the image of the embedding is not used). The
coverage field `A.covers` applied to $x$ and $E$ gives a packet
$D\in$ `A.packets x`, so this set is nonempty.

**The regular comparison.** Let $x$ be proper and $D\in$ `A.packets x`. The
hypothesis on germs gives `EndoscopicPacket.Germs` data $T$ for $D$:
regularity and right invariance of the Haar measure $\nu$ of the lower group,
an additive character $\psi$, finite types $O$ and $R$, a Whittaker datum on
the lower group for each $r\in R$, and a `GermComparison` `T.test` between
the characters of $Q$ and those of the lower packet, with the matching
relation of $D$, the source Whittaker datum $w$ and the target data. With
these instances in place, `germTest` applied to `T.test` gives two chart
sequences $C,C'$ with `T.test.Realized C C'`. Then `GermComparison.test`
turns them into a `RegularTest` over the same field $F$, and
`EndoscopicPacket.Comparison` is formed from $R$, the target data, this test,
the identity ring isomorphism of $F$ and the continuity of the identity map.
