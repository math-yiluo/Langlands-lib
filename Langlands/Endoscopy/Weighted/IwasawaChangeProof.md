# Proof of the outer Iwasawa variable in centralizer descent

`ChamberWeight.iwasawaChange` proves
[`IwasawaChangeStatement`](IwasawaChange.md). It applies
`iwasawaChange_of_descendModification` to the second component of
[`faceDescent`](FaceDescentProof.md), which proves
`DescendModificationStatement` ([FaceDescent](FaceDescent.md)). Apart from
that expansion the proof uses the Iwasawa factorizations of
`TwistedHeightData` ([TwistedHeight](TwistedHeight.md)) and one Euclidean
fact from [WeightProjectionProof](WeightProjectionProof.md). Write $H'$ and
$H$ for the twisted and centralizer heights, $a_Q$ for the face space of
$Q$ and $\operatorname{pr}_{a_Q}$ for the orthogonal projection onto it.

## Heights under multiplication

Let $D$ be height data and $P$ one of its chambers.

- `TwistedHeightData.height_radical_left`: $H_P(ug)=H_P(g)$ for $u$ in
  the radical $N_P$. Factor $g=u'mk$ along $P$ and apply `height_eq` to
  $(uu')mk$ and to $u'mk$.
- `TwistedHeightData.height_embed_left`: $H_P(mg)=H_M(m)+H_P(g)$ for a
  Levi element $m$. This is `height_mul` with the unit as compact factor.
- `TwistedHeightData.height_level`: $H_P(k)=0$ for $k$ at the compact
  level. By `height_eq` with trivial radical and Levi factors, $H_P(k)$
  is the Levi height of $1$, which vanishes by `leviHeight_mul`.

## Common face projections

`exists_parabolics_superset_of_face` shows that every face $Q$ lies in a
chamber, namely in $Q\cup S$ for a chamber $S$ of the Levi roots of $Q$
(`union_mem_parabolics`).

`exists_projectsOnFaces_sub` shows that $K-K'$ satisfies
`ProjectsOnFaces` for some values whenever $-K$ and $-K'$ are positive
orthogonal sets. On a set $Q$ lying in some chamber, choose such a chamber
$P_0$ and put $p_Q=\operatorname{pr}_{a_Q}(K_{P_0}-K'_{P_0})$; elsewhere
put $p_Q=0$. Let $Q=\operatorname{posSet}(R,q)$ with $q\in a$ be a face
and $P\supseteq Q$ another chamber. By `sub_mem_faceOrthogonal`, both
$(-K)_{P_0}-(-K)_P$ and $(-K')_{P_0}-(-K')_P$ are orthogonal to $a_Q$.
Hence so is $(K-K')_{P_0}-(K-K')_P$, and the two projections agree by
`Submodule.starProjection_apply_eq_zero_iff`. With $K=H'(j(x)y)$ and
$K'=H'(j(x))$ this is the first conclusion of the statement.

## The expansion

For any values $p$ satisfying `ProjectsOnFaces` for the change
$H'(j(x)y)-H'(j(x))$, the second conclusion is
`DescendModificationStatement` at the twisted heights $H'(j(x)y)$ and
$H'(j(x))$ and the centralizer height $H(x)$. The relation
`HeightsUnder` between the last two is `CentralizerHeightData.heightsUnder`
at $x$, and the three positivity hypotheses are those of the statement.

## The outer coefficient

`CoarseIwasawa.height_eq` shows that coarse data $T$ at a face $Q$
compute projections of fine heights: for every chamber $P\supseteq Q$ of
the twisted data and every $g$,

$$
 H^T_Q(g)=\operatorname{pr}_{a_Q}H'_P(g).
$$

Factor $g=umk$ along $P$, so that $H'_P(g)$ is the Levi height of $m$.
The radical condition of `CoarseIwasawa` writes $u=z\,l_1$ with $z$ in
the radical of $Q$ for $T$ and $l_1$ of height zero. The Levi condition
gives $l_2$ with the same image as $m$ and height
$\operatorname{pr}_{a_Q}$ of that of $m$. Then $g=z\,(l_1l_2)\,k$, and
`height_eq` for $T$ at its chamber $Q$ gives the height of $l_1l_2$,
which is the sum of the two Levi heights.

Now let $x=mnk$ with $k$ at the centralizer level and $j(mn)=z\,l$ as in
the statement. Choose a chamber $P\supseteq Q$. By `ProjectsOnFaces` and
the preceding identity, applied to $j(x)y$ and to $j(x)=z\,l\,j(k)$,

$$
 p_Q=H^T_Q\bigl(z\,l\,j(k)y\bigr)-H^T_Q\bigl(z\,l\,j(k)\bigr).
$$

`height_radical_left` removes $z$ from both terms, and
`height_embed_left` extracts the Levi height of $l$ from both, where it
cancels. Finally $H^T_Q(j(k))=0$ by `height_level`, since $j(k)$ lies at
the twisted level by `CentralizerHeightData.level`. What remains is
$H^T_Q(j(k)y)$.

## The inner weight

Write $B$ for `A.selected Q J` and $x=(mnm^{-1})(mk)$. Let $S$ be a set
of roots. If $B\cup S$ is a chamber of the centralizer data, the
hypothesis puts $mnm^{-1}$ in its radical, and `height_radical_left`
followed by `height_right` gives $H_{B\cup S}(x)=H_{B\cup S}(m)$.
Otherwise both heights vanish by the definition of
`TwistedHeightData.height`. Thus $S\mapsto H_{B\cup S}(x)$ and
$S\mapsto H_{B\cup S}(m)$ are the same function. Since `retainedWeight`
depends on the height only through this function, its two values agree.
