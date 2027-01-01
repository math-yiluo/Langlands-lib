# Descent of the action map from a projective truncation

`latticeStageDescent` proves [`LatticeStageDescentStatement`](LatticeStageDescent.md).
Write \(X\) for the reduction and \(\pi:X_K\to Y\) for the given étale
surjection. We construct a reduced projective closed subscheme \(Z\) of
\(X\) over \(k\) whose action map \(D\times_k Z\to X\) is finite and
surjective.

An affine chart of \(X\) gives a test in the functor,
so exhaustiveness supplies a stage for the chart. Compatibility of the
stage embeddings gives the same factorization at each larger index.
[`projectiveReduction`](../../AlgebraicGeometry/IndSchemePresentation/ProjectiveReductionProof.md)
supplies maps from a reduced projective scheme
to the stage and to \(X\). Pulling its surjective closed immersion into
the stage back to the chart gives an isomorphism because the chart is
reduced. Injectivity of the reduction on affine tests then identifies
the lifted chart in \(X\) with the original chart.

After extension of scalars, the images of the charts under the étale
surjection form an open cover of \(Y\). Quasi-compactness gives a finite
subcover. At the supremum of the chosen stage indices, all the selected
charts factor through a single projective closed subscheme \(Z\) over
\(k\). These factorizations persist after base change, so \(Z_K\to Y\)
is surjective.
This morphism is proper by separatedness of \(Y\) and properness of
\(Z_K\) over \(K\). It is locally quasi-finite as a closed immersion
followed by an étale map, hence finite by Zariski's main theorem.

The square formed by \(D\times Z\to D\times X\) and the second
projections is Cartesian. After base change, pasting it to the given
kernel square identifies the extended action map with the pullback of
\(Z_K\to Y\) along \(\pi\). Thus the extended action map is finite
and surjective. Finiteness descends along the faithfully flat
quasi-compact projection \(X_K\to X\) by
[`FpqcFiniteDescent`](../../AlgebraicGeometry/Morphisms/FpqcFiniteDescent.md).
The surjection \((D\times_k Z)_K\to X_K\to X\) factors through the
ground-field action map, which is therefore surjective as well.
