# Stable Jacquet duality from an open rational subgroup

`OpenDynamic χ e U M O` gives the hypotheses for using the dynamic pair of a
cocharacter of a connected reductive group inside a larger topological group
$\Gamma$. The map $e$ embeds the rational points as an open subgroup. The two
radicals $U,O$ lie in the image and pull back to the radicals for $\chi$ and
$\chi^{-1}$. The preimage of $M$ is the dynamic Levi. Each $e(\chi(t))$ must
centralize all of $M$. Inversion of the cocharacter interchanges the radicals
and preserves this last condition.

This is a derived step toward second adjunction in the opposite Jacquet
argument for the multiplicity calculation in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
arXiv:2410.13504v3, §6.4, proof of Lemma 6.4.3(1). It follows the stable-lift
construction in `LeviJacquetContragredientDynamic` and uses the uniform
stabilization theorem in `UniformCompressionStabilization`.

Over a nonarchimedean local field, `exists_unit_oppositeBasis` chooses a
nonzero field element $t$ whose powers tend to zero. Uniform contraction on
compact sets and the open cell give a cofinal basis of opposite Iwahori
contractions for $\chi(t)$. Retaining this particular form of the point
allows the full Levi centrality hypothesis to apply.

For `compactCompressionSplits_of_openDynamic`, restrict any smooth
representation along $e$. Centrality on the preimage follows by injectivity.
Uniform stabilization gives the two complementary subspaces at each adapted
compact level of the restriction. The compression retract of `OpenContraction`
then gives splitting at each adapted compact level in $\Gamma$.

Finally `exists_isStableLiftDuality_of_openDynamic` assumes closed radicals,
normalization by $M$, and mutually reciprocal Haar scaling characters on
$M$. Map the cofinal basis to $\Gamma$, apply the splitting result in both
directions, and use `exists_isStableLiftDuality_of_splits`. This yields a
natural isomorphism from the normalized $U$-Jacquet module of the smooth
contragredient to the smooth contragredient of the normalized $O$-Jacquet
module, with the stable-lift pairing formula. The theorem makes no finite
index assumption on the image of $e$.
