# Relative heights and the common central torus

Arthur, *A stable trace formula III*, §§1–3, uses both the height domain
with central data and the relative space of a Levi in the splitting
formula. To apply the support argument of pp. 39–40 with central data one
needs to know that removing the central directions leaves the relative
space embedded. The following derivation works directly with rational
characters of the groups and with the componentwise central embeddings.

## Restriction to a central subtorus

Let $T$ be a torus embedded as a closed central subgroup of a connected
reductive group $G$ over a field. For each rational character $\chi$ of
$T$, `multiple_on_central_torus` finds a rational character of $G$ whose
restriction is $n\chi$ for some positive integer $n$.

Take split components $B$ and $A$ of $T$ and $G$. By centrality the
composite $B\to T\to G$ factors through $A$ by
`IsSplitComponent.exists_factor`. Its factor $B\to A$ is a closed
immersion. Restriction from $A$ to $B$ is surjective by
`IsSplitTorus.characterRestrict_surjective_of_mono`. Lift the restriction
of $\chi$ to a character of $A$. By `characterRestriction` for $G$ the
index of the image of restriction to $A$ is finite. Multiplication by
this index gives a character restricted from $G$. The required identity
now holds on $B$ and hence on $T$ by injectivity in `characterRestriction`
for $T$. Dualizing into the additive reals and cancelling the positive
multiple proves `ambientHeight_injective_of_central`.

## The height domain

For a central torus `W` in the Levi, `centralDirections` is the range of
the dual of restriction. This is `heightImage` in additive notation.
`quotientHeight` is the quotient map by this real subspace. The inverse
image of zero under the composite with the component height is exactly
`W.componentDomain`, as expressed by `mem_componentDomain_iff`.

For `GlobalLeviEmbedding.Center`, the two central tori are identified
by an isomorphism and the embeddings commute with the inclusion of the
Levi. If a relative height projects to zero, it comes from a torus
height. Its image in the ambient space vanishes by the definition of
`relativeHeight`. By compatibility, the same is true for the torus height
transported along the isomorphism and mapped into the ambient group.
The injectivity proved above and the inverse isomorphism force the
original torus height to be zero. Applying this to differences gives
`GlobalLeviEmbedding.Center.quotientHeight_injective`.
