# Counting the simple blocks at the distinguished place

`Langlands.Endoscopy.Tempered.standardRow` proves
[`StandardRowStatement`](StandardRowStatement.md). Fix a row presented by
`PacketTable.Presents` and its block comparison `R : P.StandardRow L`.
Write $b_k$ for `R.block k` and $m_k$ for `L.mult k`. The argument uses
`R.full` to read the whole row. The inducing and residual multisets play
no separate role in this calculation.

## The standard image

By `inBlocks`, every member of `assemble R.block L.mult` is some $b_k$.
Thus `R.arthur` gives Arthur dimension one for every member, and the
criterion in `Presents` gives temperedness. If the catalog group is even
orthogonal, `PacketTable.kind` and `PacketTable.group_eq` identify the
input kind as even orthogonal. Then `R.series` rules out the unitary series
and `R.alternating` rules out the alternating target. Consequently
`LocalData.signs` sets `special` to true.

Use the representative $\rho$ supplied by `Presents`. In its trace formula,
`R.full` groups the summands into $m_k$ copies of each $b_k$. Applying
`R.trace` to these copies gives, at every Arthur source element $z$,

$$
\operatorname{tr}\rho(z)=\sum_k m_k\operatorname{tr}\bigl(L.\mathrm{rep}_k(z_1)\bigr),
$$

where $z_1$ is the Langlands source coordinate.

## Identifying the classes

Write $X$ for the row's `ECR.Parameter`. For a good block $b_k$,
`X.other` excludes it from both the bad multiset and its conjugate dual.
Thus `inGoodPart` counts just the good occurrences. Injectivity of `R.block`
gives the other count in `readClasses`, so

$$
\#\{j\mid X.\mathrm{block}(j)=b_k\}=\operatorname{count}_{X.\mathrm{blocks}}(b_k)=m_k.
$$

Every good occurrence belongs to the full multiset. Choose its simple
index and tag each class $c$ by the index $t(c)$ of a representative.
Equality of catalog blocks defines the equivalence relation on occurrences,
so $b_{t([j])}=X.\mathrm{block}(j)$ for every $j$, and the tag is injective.
Every tag is good and has positive multiplicity by `R.good` and `L.positive`.
Conversely, the count above gives an occurrence for each active index.
The dimension equality `R.dim` and the count give the dimension and fibre
cardinality fields of [`Signs.Classes`](PacketSignsStatement.md).

## A raw sign vector

Let $F=X.\mathrm{family}$ and let $x$ be the word component. In `readWord`,
extend the class sums $a_{t(c)}=(F.\mathrm{collapse}\,x)_c$ by zero at
inactive indices. Reindexing the determinant sum by the tags gives the
following equality in $\mathbf F_2$ by
[`GoodFamily.classDet_collapse`](../Packet/CollapseProof.md).

$$
\sum_k a_k\dim b_k
=\sum_c (F.\mathrm{collapse}\,x)_c\, F.\mathrm{classDim}(c)
=F.\mathrm{det}(x).
$$

When `special` is true, the hypothesis $x\in F.\mathrm{plus}$ makes this
sum zero. This proves membership in `Signs.raw`. In the regular regime,
every index of multiplicity two is active by `Pattern` and positivity.
Its class therefore has two occurrences, and `Reflects` gives the bit one
there. The same vector $a$ witnesses `Signs.InSum` for its projection.
In the symplectic double and orthogonal triple regimes `InSum` holds for
every projection by definition.
