# Transport of Haar measure along a local group isomorphism

`Langlands.Ngo.Nonstandard.haarTransport` proves
[`HaarTransportStatement`](HaarTransport.md). Let $G,H$ be second-countable
locally compact Hausdorff groups with their Borel spaces. Suppose a continuous
homomorphism $f:G\to H$ is injective on a compact open subgroup $U$ and $f(U)$
is open. A left Haar measure on either group determines a unique left Haar
measure on the other for which the masses of some such subgroup and its image
agree. The same equality then holds on every measurable part of every such
subgroup.

## Fixing the scale on a subgroup

Write $i:U\to G$ for inclusion. The map $j=f\circ i$ is an embedding because
it is a continuous injection from a compact space to a Hausdorff space. Its
image is open by hypothesis. Thus both $i$ and $j$ are open embeddings.
`IsCompactOpenIso.isOpen_image` also gives openness of $f(E)$ for each open
$E\subseteq U$.

Given Haar measures $\mu,\nu$ on $G,H$, the proof uses
`Measure.IsHaarMeasure.comap` to pull them back along $i,j$ to Haar measures
on the compact group $U$. For $E\subseteq U$ the two pullbacks evaluate on
$i^{-1}(E)$ as $\mu(E)$ and $\nu(f(E))$, by
`MeasurableEmbedding.comap_apply`. This calculation works even for arbitrary
subsets with Lean's outer measure evaluation.

Let $W\le U$ be open in $G$. Its preimage in $U$ is closed, hence compact,
and is open and contains the identity. `Measure.haarMeasure_unique` expresses
each pullback as its mass on this preimage times the same normalized measure.
Consequently $\mu(W)=\nu(f(W))$ suffices for equality on all parts of $U$.

In `MatchesHaar.image_eq`, let $V$ be a subgroup witnessing the match. Apply
the preceding calculation first on $V$ with its own mass to obtain equality
on $U\cap V$. Apply it again on $U$ with $W=U\cap V$ to get the desired
equality on each $E\subseteq U$.

## Determining the ambient measures

Both $U$ and $f(U)$ are nonempty compact open sets. For a prescribed $\mu$,
scale the Haar measure giving $f(U)$ mass one by the positive finite number
$\mu(U)$. This gives a matching $\nu$. Any matching measure has that prescribed
mass on $f(U)$ by `MatchesHaar.image_eq`, so Haar uniqueness on $H$ gives
uniqueness of $\nu$. For a prescribed $\nu$, normalize on $U$ with mass
$\nu(f(U))$ and use uniqueness on $G$. Neither construction needs a global
inverse to $f$.

## Relation to the centralizer measures

[Ngô, *Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7),
p. 25, immediately before Theorem 1.12.7, transports Haar measures in both
directions on the centralizer tori.
[Halleck-Dubé, *The weighted fundamental lemma for non-split groups*](https://arxiv.org/abs/2611.26750v1),
Remark 17.7, p. 173, explains the use of sufficiently small compact open
subgroups. This proof begins with the local isomorphism hypothesis. Establishing
it for the tori and comparing orbital integrals are separate steps.
