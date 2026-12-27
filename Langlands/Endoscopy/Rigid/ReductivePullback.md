# Pullback of a z-extension over the quotient

This construction supplies auxiliary reductive objects for the uniqueness argument in `ReductiveIsomorphismUniquenessProof`. Let \([Z\to G]\) have quotient \(q:G\to\bar G\). Given a z-extension \(p:H\to\bar G\), form
\[
P=G\times_{\bar G} H,\qquad z_P(a)=(z(a),1).
\]
The Lean model for \(P\) is `subgroupIntersection X.q t.p`. Its projections commute with the quotient maps and `pullZ_fst` and `pullZ_snd` give the two components of \(z_P\).

## Exactness and reductivity

`quotient_pullback` treats either orientation of the square. Given an fppf quotient with a central subgroup and a lift of that subgroup having trivial second component, the lift is monic by its first projection. On arbitrary test schemes the two projections determine a point of the pullback. A point in the kernel of the second projection has first component in the original kernel, hence comes from the lifted subgroup. Conversely the lifted subgroup maps to the identity. Centrality follows on both projections. Base change preserves the quotient's geometric properties, and the lifted subgroup is closed by comparison with the kernel.

Apply this first to \(p\). The projection \(P\to G\) has the same torus kernel as the z-extension. Affineness follows by base change and composition, and `IsConnectedReductive.of_torusKernel` proves `pull_reductive`. This allows `pull` to use the chosen derived subgroup and simply connected cover of \(P\).

Apply the calculation again to \(q\), assuming that \(q\) is an fppf quotient by the range of \(z\). Then `pull_quotient` identifies the quotient of \(P\) by \(z_P\) with \(H\). Over an algebraically closed field `quotient_points` gives surjectivity on points, and `quotient_kernel` identifies the kernel on points. Together with finiteness of the original \(Z\) these facts give `pull_valid`.
