# Restricting split charts along a subgroup inclusion

`SplitChart.Subsystem M R j` is a criterion for putting a chart on a given
subgroup. The ambient chart $M$ has indices $W$ and we require $R\subseteq W$.
The inclusion $j:H\to M.G$ is a closed immersion of a connected reductive
group over $k$. The torus inclusion of $M$ must factor through $j$ over $k$.
After base change to $K=\bar k$, the differential of $j$ must have in its
image precisely those ambient root vectors whose indices lie in $R$.

Under these assumptions `Subsystem.chart` constructs a split chart on $H$.
`Subsystem.restricts` gives compatibility with $M$, and `Subsystem.rational`
gives rationality whenever $M$ is rational. These assertions apply over any
field $k$.

## Pinning and coordinates

The lifted torus is geometrically maximal because its composite with the
closed immersion is maximal. Apply `rootDatumExistence` over $K$, choose a
base and use `RootPinning.ofSplitMaximalTorus` for a pinning. The Galois
action on the character lattice is unchanged since we used the same torus over
$k$. Its triviality for $M$ implies triviality on the root datum of $H$.

`LeviCoordinates.ofRootImage` identifies the roots and coroot pairings from
the support condition using the identity on the common torus. For each
$a\in R$, choose a preimage of the corresponding ambient root vector.
It is nonzero and belongs to the desired weight space by equivariance and
injectivity of the differential. `InitialExpansion.decomposition` combines
these vectors and the toral tangent space into an isomorphism. Composing with
`InitialExpansion.toralEquiv` in the inverse direction and the Lie algebra
base change equivalence gives the chart expansion.

## Compatibility and rationality

Toral coordinates have unique tangent representatives in the split torus.
Thus the factorization of its inclusion identifies both toral expansions.
On the root coordinates the inclusion sends each chosen vector to the
prescribed vector, so reindexing the sum by $R\hookrightarrow W$ extends the
coefficients by zero. Linearity gives the full expansion identity. Torus
points and character values agree by construction.

More generally, `Restricts.rational` descends rationality to any restriction.
Apply the injective differential of the inclusion to the two desired Galois
identities. It commutes with the Galois action by `lieKernelHomLinear_map` and
takes both kinds of vectors to the corresponding ambient vectors. The
identities follow from the rationality of $M$.
