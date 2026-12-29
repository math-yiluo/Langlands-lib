# Matching branches from one section of a norm chart

These are local constructions for the matching sums of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.2.4 pp. 34–35,
used in simultaneous transfer as in I.4.11–12 pp. 98–99
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
The constructions concern the [regular branches](RegularForward.md) of a
single local matching problem over a nonarchimedean local field.

Let `point` map a parameter space $T$ into the strongly regular rows, and
fix $a\in T$. In characteristic zero, take a choice $P$ of regular source
points indexed by rows. Assume that for every $t$ the chosen points at
`point a` and `point t` are matches with common conjugators, which may
depend on $t$. Only the rows in the image enter this assumption.

`LocalMatching.NormEnumeration.nonempty` uses [reindexRows](NormReindex.md)
to obtain finite representative systems and bijections from the central
system. The image of a central representative under each such bijection
defines its `track`. Joint conjugacy gives the exact central value by
injectivity of scalar extension. Composing the chart's source conjugator
with the joint conjugator gives `diagrams` for each track.

`NormEnumeration.branch` assumes local compactness of $T$, continuity of
the regular row at $a$, properness of each joint orbit map `orbit` and
[relative factor variation](FactorVariation.md) along the resulting pairs.
The orbit map retains $t$ as its first coordinate and uses the quotient
by the full centralizer at $a$. The [norm track](NormTrack.md) construction
supplies full orbital constancy. The bijections enumerate the tracks for
all $t$, so `branchOfVariation` applies directly. This leaves the existence
of the distinguished matches and the analytic hypotheses as inputs.

`LocalMatching.branchOfEmpty` uses only continuity of the row at $a$ and
emptiness of the matching locus near $a$. Membership forces the finite
representative types there to be empty. Their unique bijections give the
enumeration and every assertion indexed by a central representative is
vacuous.
