# Weight estimates by truncation and stratification

`Langlands.Geometry.Perverse.tensorWeights` proves the estimates in
[TensorWeights](TensorWeights.md). Work with Weil complexes on a separated
scheme of finite type over a finite field $k$ and use the same embedding
$\iota:\overline{\mathbf Q}_\ell\to\mathbf C$ throughout.

## A fixed change of weight

Suppose a triangulated endofunctor $\Phi$ takes every sheaf of weights
at most $t$ in degree zero to a complex of weights at most $t+c$, for all
real $t$. Then it raises the bound by at most $c$ on all mixed complexes
with an upper weight bound. In `mixed_map_add` we induct on the length of
an interval containing the cohomology of $L$. If $d$ is the last possible
degree, `exists_distTriang_truncLT` and `exists_iso_singleComplex` give
the two outer terms of its truncation triangle. Below $d$ the left map
induces isomorphisms on cohomology, so the lower truncation retains the
bound $w$ of $L$. The right map induces an isomorphism in degree $d$.
Thus the third term is $G[-d]$ with $G$ of weights at most $w+d$.
The shift on $\Phi(G)$ brings the bound $w+d+c$ back to $w+c$.
Extension stability proves the claim, starting with the zero complex.
This adapts the truncation argument of
`WeilComplex.IsMixedOfWeightsAtMost.map_of_forall_toComplex` in
`WeilConjectures.DeligneLaumon.Reduction.Weights` at commit
`a25955cde4f85f67bef3149a6efc3efe20c22132` to endofunctors with an
arbitrary real change $c$ in the bound.

## From lisse sheaves to arbitrary complexes

Let $M$ have weights at most $w$. For a lisse punctually pure sheaf $F$
of weight $v$, the [lisse tensor calculation](LisseTensorWeightsProof.md)
and the [derived tensor comparisons](WeilTensorProof.md) give the estimate
on sheaves. Apply `mixed_map_add` to tensoring by $F[0]$ and use symmetry
to obtain the bound $w+v$ for $F[0]\otimes^L M$.

For a general punctually pure $F$, apply a triangulated model of
tensoring by $M$ to the open–closed triangle of $F[0]$. For either
immersion $f$, the relevant outer term becomes
$$
 Rf_!\big((f^*F)[0]\otimes^L f^*M\big)
$$
by the compact projection formula and the comparison of $Rf_*$ with
$Rf_!$ for a closed immersion. The pullbacks preserve the input bounds,
and $Rf_!$ preserves the upper bound. This proves `mixed_tensor_glue`.
On a nonempty reduced scheme take a dense open on which $F$ is lisse.
The reduced closed complement has strictly smaller image in the original
scheme, so Noetherian induction applies. An empty scheme has vacuous
weight bounds. Using the empty open and the reduction as complementary
pieces gives the assertion without reducedness.

A mixed sheaf admits a filtration by punctually pure quotients of weights
at most its bound. Apply the same triangulated model to the triangles of
the successive short exact sequences. Extension stability gives the
bound for the mixed sheaf. A second use of `mixed_map_add`, now with
$c=w$, proves `mixed_tensor` for an arbitrary complex $K$ of weights
at most $v$. The resulting upper bound on $K\otimes^L M$ is $v+w$.

## Internal Hom and fixed vectors

Keep the upper bound $v$ on $K$ and suppose $M$ has weights at least
$w$. Then $DM$ has weights at most $-w$. Applying `weilHom_target_iso`
to $M\simeq DDM$ and using `weilTensor_dual` gives
$$
 R\mathcal Hom(K,M)\simeq R\mathcal Hom(K,DDM)
 \simeq D(K\otimes^L DM).
$$
Dualizing and applying biduality once more identifies
$D R\mathcal Hom(K,M)$ with $K\otimes^L DM$. The upper bound $v-w$
on this tensor is precisely the lower bound $w-v$ on internal Hom.
By [cohomological weights](CohomologyWeightsProof.md), every Frobenius
eigenvalue $\alpha$ on $H^i(\bar X,R\mathcal Hom(K,M))$ satisfies
$|\iota(\alpha)|\ge (\#k)^{(w-v+i)/2}$. When $v<w+i$, this excludes
the eigenvalue $1$ and forces every fixed vector to vanish.
