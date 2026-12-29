# Invertibility on the ordered image and the opposite order

Let $G$ be profinite of invertible pro-order over a field $k$.
For `D : Parahoric.Pair ι` assume `D.IsProduct`, meaning that $U,V$ are
closed and multiplication $U\times L\times V\to G$ is bijective.
Inversion gives the same condition for `swap D` with $U,V$ exchanged.
For a smooth $N$, put $P=e_U$, $Q=e_V$ and $R(N)=PQ N$.

The key lemma `avg_injective_on_product` says that $Q$ is injective on
$R(N)$. Suppose $x=PQy$ and $Qx=0$. For $g=v\iota(l)u$, one has

$$
  Qgx=Q\iota(l)x=\iota(l)Qx=0
$$

by $U$-invariance of $x$, right absorption of $V$ by $Q$ and normalization.
Consequently $Q$ vanishes on the span $W$ of the entire $G$-orbit of $x$.
Complete reducibility (`extend_map` applied to the inclusion of $W$)
gives a $G$-equivariant retraction and hence an endomorphism $r$ of $N$
with image in $W$ fixing $x$. Naturality now gives
$x=rPQy=PQry=0$. This argument works over a nonsplitting field.

For $x\in R(N)$, $Qx=QPx$ belongs to the opposite image. Applying the
lemma there and then on $R(N)$ proves that $PQ$ acts injectively on
$R(N)$. In finite dimension this is bijectivity. For any $PQy$ in the
general case, apply this result in the finite-dimensional span of the
orbit of $y$ and use naturality along its inclusion (`exists_finite_map`,
`surjective_res_of_finite`). Hence `resAut D hG hprod` is the natural
automorphism given by $PQ$. Applying $Q$ gives `swapRes`, a natural
isomorphism $PQ N\to QP N$. Surjectivity follows by composing the two
swap maps in the order giving the automorphism on $QP N$.

When $L$ is also profinite of invertible pro-order, `swapInd` identifies
the two inductions by uniqueness of right adjoints. The comparison is
chosen using the map from opposite restriction to restriction. Transposing
its composite with the right counit and using `rightCounit_apply` shows
that it acts on inducing functions by left $U$-averaging
(`swapInd_apply`).

Compare Crisp–Meir–Onn, *A variant of Harish-Chandra functors*,
arXiv:1607.04486v1, Proposition 2.13 and Theorem 2.15, pp. 9–10, and
Dat, arXiv:math/0607405v1, Proposition 2.2, pp. 4–6. The result here is
about the image on representations. It provides no central distribution.
In adapting `Langlands.Representation.Parahoric.Ordered`, the argument
with $W$ uses the genuine product and semisimplicity in place of
positivity. It needs no compatible normal subgroup basis and makes no
invertibility claim for arbitrary normalized pairs.
