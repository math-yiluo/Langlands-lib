# Isotypic projections and parahoric restriction

Let $M$ be an irreducible smooth complex representation of the middle
group of a closed product as in `Pair.IsProduct`. For any smooth $N$ of
$G$, let $p$ project to the $I M$-isotypic part of $N$ and $q$ to the
$M$-isotypic part of $R N$. Here `typeProjector` uses the canonical
`KFiniteDual.IsotypicProjection.intertwiner` and compact semisimplicity.
Then `Pair.res_typeProjector` gives $R(p)=q$. In particular, the ordered
projection $P_N:N\to R N$ satisfies $P_N p=q P_N$
(`Pair.project_typeProjector`).

This is a consequence of the adjunctions and irreducibility in Dat,
Corollary 2.9, and Crisp–Meir–Onn, Theorems 2.15(2–3) and 2.20(1–2).
It concerns maps of the representations themselves and uses no character
normalization. The range of each isotypic projection is the sum of images
of all maps from the given irreducible. Idempotence implies that the
projection fixes all these maps. Thus two maps out of the ambient object
agree after precomposition with the projector if they agree on all these
images.

To show $qR(p)=R(p)$, transpose via $R\dashv I$. Naturality moves $p$
onto the source, so it suffices to compare on each $b:I M\to N$.
Transposing back reduces this to $qR(b)=R(b)$, since $R I M\cong M$.
For $R(p)q=q$, test on each $a:M\to R N$. Such a map corresponds via
$I\dashv R$ to $b:I M\to N$, and $p b=b$. Finally $q$ commutes with
$R(p)$ by naturality of the canonical isotypic projector.
