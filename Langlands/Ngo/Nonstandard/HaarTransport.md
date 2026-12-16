# Matching Haar measures through a local isomorphism

[Ngô, *Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), p. 25, transports Haar measures on the regular centralizer tori just before Theorem 1.12.7. [Halleck-Dubé, *The weighted fundamental lemma for non-split groups*](https://arxiv.org/abs/2611.26750v1), Remark 17.7, p. 173, describes the use of compact open subgroups. This module states the measure-theoretic comparison and its independence of a choice of integral multiple. Its namespace is `Langlands.Ngo.Nonstandard`.

## Local transport

Let $G,H$ be second-countable locally compact Hausdorff groups with their Borel measurable spaces. Let $f:G\to H$ be a group homomorphism. For an open subgroup $U\leq G$, `IsCompactOpenIso f U` asks that $f$ be continuous, $U$ compact, $f$ injective on $U$ and $f(U)$ open in $H$. Thus $f$ restricts to a topological group isomorphism $U\simeq f(U)$ by compactness and separation.

`MatchesHaar f μ ν` means that $\mu,\nu$ are left Haar measures on $G,H$ and for some such $U$,
$$
 \mu(U)=\nu(f(U)).
$$
In particular the normalization is local even when $f$ has a kernel or its image is proper. The ambient group measures used in orbital integrals have a separate normalization.

`HaarTransportStatement f` assumes the existence of at least one such $U$. It asserts that each Haar measure on either side determines a unique matching measure on the other side. Moreover, for any matching pair, every open subgroup $V$ satisfying `IsCompactOpenIso f V` and every measurable $E\subseteq V$ satisfy
$$
 \mu(E)=\nu(f(E)).
$$
The reason is that one can normalize the second measure by the positive finite mass of the first subgroup. On that subgroup the restricted measures correspond by uniqueness of Haar measure with specified total mass. The intersection with $V$ is again compact and open, hence has positive finite mass. It fixes the scale on $V$ too. This gives both the independence of the subgroup and uniqueness on the ambient group.

## Changing the integral multiple

Suppose $H$ is commutative. For $n\in\mathbf N$, `IsLocalPowerAutomorphism H n` means that $y\mapsto y^n$ maps some compact open subgroup bijectively to itself. For continuous homomorphisms $f,g:G\to H$ such that
$$
 f(x)^m=g(x)^n\qquad(x\in G)
$$
and with both $m,n$ satisfying this power condition, `HaarPowerStatement f g m n` asserts that `MatchesHaar f μ ν` and `MatchesHaar g μ ν` are equivalent for every pair of measures.

Indeed, shrink a witnessing subgroup for $f$ by intersecting with the inverse images under $f,g$ of the respective power subgroups. Each power map is a continuous automorphism of its compact subgroup and preserves the restricted Haar measure. The common map on the smaller subgroup is injective with open image. Inverting the second power map there gives the same properties for $g$ and preserves the mass. The reverse direction interchanges the maps.

For rational character pullback, two integral multiples $a,b$ give the displayed relation with $m=b$ and $n=a$ on the corresponding tori. The application requires proving that the chosen multiple gives a local isomorphism and that prime-to-residue-characteristic powers are automorphisms on small compact open subgroups. The two statements here keep these topological inputs explicit.
