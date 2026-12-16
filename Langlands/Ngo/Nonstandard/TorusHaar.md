# Compatible measures on a pair of local tori

[Ngô, *Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), p. 25, uses compatible Haar measures on the regular centralizers in Theorem 1.12.7. [Halleck-Dubé, *The weighted fundamental lemma for non-split groups*](https://arxiv.org/abs/2611.26750v1), Remark 17.7, p. 173, describes the normalization by transport on sufficiently small compact open subgroups. Here the comparison is stated for tori with specified character data over a nonarchimedean local field $F$ of residue characteristic $p$.

## Matching

Use [integral coordinates](TorusRealization.md) $e:X_A\simeq X^*(T)$ and $d:X_B\simeq X^*(U)$ on geometric characters. The type `pointMeasure T` uses the Borel sets of the canonical topology on $T(F)$. For `ψ : Isogeny A B`, the relation `PairedHaar ψ e d μ ν` requires a morphism $f:T\to U$ with
$$
 e^{-1} f^* d = n\psi^* \quad\text{on rational characters},\qquad (n,p)=1,
$$
such that `MatchesHaar` holds for $f(F)$ and the two measures. Thus both are Haar measures and there is a compact open subgroup $K\subseteq T(F)$ mapped isomorphically onto an open subgroup with
$$
 \mu(K)=\nu(f(K)).
$$
The definition does not prescribe a mass for either maximal compact subgroup.

## Existence and independence

`TorusHaarStatement` assumes that $T,U$ are tori, $p$ is [good for the lattice comparison](CharacterLattices.md), and the two actual Galois actions in these coordinates intertwine under $\psi^*$. It says that every Haar measure on either side determines a unique partner. For **every** representative $f$ with multiplier coprime to $p$, `PairedHaar` is equivalent to `MatchesHaar` for $f(F)$.

Here are the ingredients for this assertion.

* `TorusIntegralModelStatement` asserts existence of an integral model for any torus over $F$. One can embed it into a general linear group and take schematic closure in the standard integral model. This requires no smoothness of the model.
* [Realization in both directions](TorusRealization.md) gives morphisms whose composites act on points by a power prime to $p$. Thus the [compact open criterion](ProPIsogeny.md) applies, and [Haar transport](HaarTransport.md) gives existence and uniqueness for that representative. For two representatives with multipliers $m,n$, their $n$-th and $m$-th powers agree. Both powers are bijective on a sufficiently small pro-$p$ subgroup of the target. This explains independence of the multiplier.

`PairedHaarCoordinatesStatement` addresses a separate choice. If $e'^{-1}e$ and $d'^{-1}d$ intertwine under $\psi^*$ after rationalization, changing from $(e,d)$ to $(e',d')$ leaves the relation unchanged. The same $f,n$ work in both sets of coordinates. For regular centralizers the compatibility of the actual Galois actions and of changes of coordinates must be established from the cameral data.
