# Evaluation and the right counit for an actual product

Let $G,L$ be profinite of invertible pro-order over $k$ and let
`D : Parahoric.Pair ι` satisfy `D.IsProduct`. For the ordered image
functors $R,I$, `resIndIso D hG hL h` is a natural isomorphism
$RI\simeq\mathrm{id}$. Its forward map is the counit of $R\dashv I$
(`resIndIso_hom`).

For $x\in M$ smooth, take the continuous middle coordinate $m$ furnished
by `Pair.exists_middle` for the closed bijective product. The function
$f(g)=m(g)x$ is left $L$-equivariant by normalization of $U$. It is
locally constant since $x$ has an open stabilizer, and factors through an
open normal level on the profinite group. This proves its smoothness for
right translation (`exists_seed`). The function is constant with value
$x$ on $UV$. Averaging twice therefore gives $(Tf)(1)=x$, proving
`ind_eval_surjective`. The identity $\epsilon_M(PQf')=f'(1)$ for
$f'\in IM$ now gives surjectivity of the counit.

Any element of $RIM$ is left $V$-invariant, right $U$-invariant and
left $L$-equivariant. The decomposition $G=V\iota(L)U$ shows it is
determined by its value at $1$ (`resInd_eval_injective`). Since $PQ$
is invertible on this image by `resOp_bijective`, write two elements as
$PQa,PQb$ for $a,b\in RIM$. Equality of counit values says $a(1)=b(1)$,
hence $a=b$. This proves `rightCounit_bijective` without identifying the
counit itself with raw evaluation on the image.

This is the field version of `Langlands.Representation.Parahoric.Product`.
Compare Dat, arXiv:math/0607405v1, Définition 2.1 and Corollaire 2.9(ii),
§2, pp. 4–8, and Crisp–Meir–Onn, arXiv:1607.04486v1, Theorem 2.20(2),
p. 12. Ordinary profiniteness suffices for the open normal level used
above. A basis of normal subgroups respecting the decomposition is not
required.
