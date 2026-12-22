# The canonical L-embedding of the double cover of a maximal torus

`CanonicalEmbeddingStatement` states Kaletha, *On L-embeddings and double covers of tori over local fields*, §4.1 (4.1.1), pp. 1252–53, in the Weil form. This is the embedding used in *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, §2.8, Construction 2.8.3, p. 41, with trivial additional twist. The target here is the ordinary L-group of $G$.

Take the roots of a maximal torus $T$ over its finite Galois splitting field $K$. Use the reduced root pairing of the given inclusion. The complex group, its pinned splitting and the torus identification are supplied in the sense of `IsPinnedRealization` in `Langlands.Endoscopy.Cover.PinnedTitsProduct`. In particular the simple Tits lifts and their braid relations are properties of the input pinning. Let $q$ denote the projection from $W$ onto $\operatorname{Gal}(K/F)$.

For a cocycle $t$, `weilPullback` is the subgroup of ${}^LT_t\times W$ whose two projections to the Galois group agree. Its topology is the subspace topology. Write $(z,w)$ for `weilPoint`, with Galois coordinate $q(w)$. The cocycle $1$ gives the ordinary semidirect product. `CanonicalEmbeddingLaw` requires a unique base gauge $p$ and, for each such gauge, a unique continuous injective homomorphism from the pullback for $t_p$ to the given matrix L-group with formula

$$
(z,w)\longmapsto (j(z)\, n(\omega_T(q(w)))\, s(w),w).
$$

Here $s(w)$ is the matrix component of the pinned section and $n$ is specified by reduced words as in `TransferFactor.IsGaloisWeylTwist`. Multiplication uses the factor set of Langlands–Shelstad §2.1, Lemma 2.1.A. The construction has no χ-data input.

For a parameter $\phi(w)=(r(w),q(w))$ of this cover, `ParameterTwist` specifies the continuous group isomorphism from the ordinary Weil form to the twisted one by $(z,w)\mapsto(zr(w),w)$. The statement requires existence and uniqueness for every such parameter. This is the twist appearing in Langlands–Shelstad §2.6 when $r$ comes from χ-data.

For changes of choices the statement uses the explicit relations in `RelatedPinnings`, following Langlands–Shelstad §§2.6.1–2.6.2 and Lemma 2.6.A (retained PDF pp. 19–20). A Weyl element carries the new base to the old one and reindexes the simple root homomorphisms. A dual group element conjugates the pinning and section. For two realizations so related, the resulting maps are conjugate by a dual group element after applying the transition $(z,w)\mapsto(zs_{p/r}(q(w)),w)$ from the first gauge $p$ to the second gauge $r$. The change of pinning is given explicitly in the hypothesis. The statement makes no classification claim about abstract pinnings.
