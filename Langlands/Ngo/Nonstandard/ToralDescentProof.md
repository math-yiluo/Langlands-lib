# Descent of the paired toral quotient diagram

`Langlands.Ngo.Nonstandard.toralDescent` proves [ToralDescentStatement](ToralDescent.md). It makes explicit the final twist in Ngô Bảo Châu, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), §§1.12.5–6, pp. 24–25. The construction uses the two given toral twists over $S$ with their common right étale torsor $\rho$. The uniqueness assertion specifies the maps in every frame of $\rho$.

## The isomorphisms

Assume both lattice indices are units in $R$. The [split comparison](ToralSchemesProof.md) gives an isomorphism $t$ from the algebra of Cartan functions for $B$ to that for $A$, together with its restriction $c$ on invariants. The corresponding maps of schemes $\tau,\nu$ go from $A$ to $B$. For each $d\in D$, the character identity in `ψ.ActsTogether (a d) (b d)` supplies the rational square in [toralEquivariance](ToralEquivarianceProof.md). Consequently both maps commute with the respective actions. Pullback along $S\to\operatorname{Spec}R$ preserves the two identities.

For either pulled back isomorphism, `descendIso` obtains equivariance of the inverse by composing with the forward map and cancelling. It applies [twistMap](../EtaleTwistMapProof.md) to both directions. By `IsTwistOf.comp`, the two composites have the frame expressions of the respective identities. Hence `IsTwistOf.unique` identifies them with the identities. This gives the required pair $g,h$.

In `paired_unique`, [toralComparison](ToralComparisonProof.md) first forces the same $t$ for any two pairs and then the same $c$ for that $t$. Applying `IsTwistOf.unique` to the forward maps gives equality of the two isomorphisms in each component.

## The cover and regular opens

It now suffices to treat the constructed pair. The frame expressions for $\pi_N\circ g$ and $h\circ\pi_M$ are the pullbacks of $\pi_B\circ\tau$ and $\nu\circ\pi_A$, respectively. The split quotient square equates these, so uniqueness gives the twisted square.

To show $h^{-1}(N^{\rm reg})=M^{\rm reg}$, `opens_ext` pulls the torsor back to the source characteristic space. Its local sections give an étale cover with frames, and every point lifts to a member of the cover. Thus it suffices to compare inverse images on tests with frames. In each frame `regular_of_split` writes the test map in split coordinates and applies `ToralTwist.regular_chart` on both sides. The first projection of the pullback commutes with the map induced by $\nu$, so the remaining equality is the pullback of
$$
 \nu^{-1}(\mathfrak c_B^{\rm reg})=\mathfrak c_A^{\rm reg}.
$$
If $2$ is a unit this follows from the split comparison. When both root sets are empty, `rootDiscriminant_val` expresses each discriminant as the empty product $1$. Both basic opens are then the whole space over any $R$, including in characteristic two.
