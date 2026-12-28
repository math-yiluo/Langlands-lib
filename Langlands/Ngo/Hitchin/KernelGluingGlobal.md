# Gluing pairs when the orbit map is invertible off the marks

## The open complement and its punctured discs

The finite set `markSet S` is the image of the prescribed points in the geometric curve $Y=X_\Omega$. The lemmas of [KernelGluingPoints](KernelGluingPoints.md) give closedness of each mark and an inverse `markOf` on the image. They also imply `compl_le`, the inclusion of the open complement in $V$. The projection from that open in the family over $A$ thus factors through $V$, giving `isIso_away` for the pullback of $j$.

The coordinates `coords` come from the given discs at the inverse images of the marks. Transporting the comparisons of [KernelGluingDisc](KernelGluingDisc.md) gives `compare_at` and the isomorphism `atIso` over the family. Each family puncture maps to the complement by `DiscProduct.punctureOpen`, so invertibility persists there (`isIso_at`). The puncture comparison gives `puncturedIso_mark` for the loop puncture and then `puncturedIso_all` for each original index in $S$. The lemma `isIso_orbit_of` turns invertibility of the pulled back $j$ into invertibility of the pulled back unit orbit map.

## Gluing on the family

For this argument take a separated smooth curve of relative dimension one over a perfect field, closed marks with coordinates, and an algebra over the field. On the resulting family consider an affine, flat, locally finitely presented group $G$ acting on an affine target $Z$ with a point $z$. The comparison `pairPatches` is `FamilyDisc.indexedPairGluing` with `FamilyDisc.cartierDiagramStatement`, expressed using the restriction functors on the complement and the discs. `discRight` applies `DiscProduct.pairDisc` and projects to the disc object. This identifies the disc component of the gluing functor with actual pullback of a pair.

Assume the orbit map at $z$ is invertible over the complement and each puncture. To obtain `nonempty_hom_of_discs`, combine the given disc arrows with the arrow on the complement from `fiberIso`. The compatibility squares commute because the puncture fibres have at most one arrow between two objects (`fiber_subsingleton`). Full faithfulness of the gluing functor lifts the resulting arrow.

For `exists_of_discs` take on the complement the restriction of the trivial torsor with its orbit map (`orbitPair`). The puncture isomorphisms to the prescribed disc data exist by `fiberIso`. Apply `DiscFrames.glue` and use `DiscFrames.glueDisc` followed by `discRight` to identify the restrictions. This direction only uses orbit invertibility on the punctures.

The final two lemmas allow isomorphic models of the discs. `DiscFrames.pairComparison` identifies pullback with reindexing of restrictions. Reindexing back along the inverse isomorphism recovers the prescribed object by `reindexComp` and `reindexId`.
