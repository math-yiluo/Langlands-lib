# The simple factors of the middle term

`StarMiddleSeriesStatement` is a refinement step for the cuspidal specialization of the geometric formula in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, Theorem C.1.1, pp. 166–167.

Fix two successive table Levis $L$ and $P$ with the same general linear rank. Suppose the normalized Jacquet module of $\tau$ at $P$ has simple factors $Z_j\boxtimes q_j$. Let $F$ be a functor from the lower Levi to the upper one preserving zero morphisms and short exact sequences. Suppose that for every listed factor its image is equivalent to
$$
Z_j\boxtimes \operatorname{Ind}_P(Y\boxtimes q_j),
$$
with normalized induction and each $Z_j$ irreducible. If the latter induction has simple factors $a_{jk}$, then the image of the Jacquet module under $F$ has simple factors $Z_j\boxtimes a_{jk}$, indexed by the pairs $(j,k)$. Each list counts repetitions and is taken up to permutation. `TableLevi.tensorLeft` forms the tensor in the coordinates of the specified Levi.

This is a conditional assertion about the middle term. Identifying a geometric subquotient with that image and establishing the hypotheses on $F$ are separate inputs.
