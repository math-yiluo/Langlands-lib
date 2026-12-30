# Geometric lifting for the neutral norm and differences

The theorem `inducedNeutralLifts` proves `InducedNeutralLiftsStatement`. For each geometric extension of the constants, it lifts bundles for the neutral fixed group along the norm from $K$ and bundles for the neutral norm kernel along the differences from $W$. The proof lifts transitions on punctured étale neighbourhoods. It uses the two full kernels separately through their torus properties on the regular open.

## Extension of constants

For a smooth surjection of smooth affine groups and a geometric extension $\operatorname{Spec}\Omega\to\operatorname{Spec}k$, `geometric_lift` takes the pulled-back quotient on $X_\Omega$. The curve stays smooth of relative dimension one, proper and geometrically connected. The projection $X_\Omega\to X$ is surjective, so the inverse image of the specified open $O$ is nonempty. For any field point in this inverse image, compose it with the projection to $X$. The base change composition isomorphism compares the source and target at the two points. For the kernel, first use `kernelBaseChangeIso` and then the same composition comparison. The torus hypotheses therefore give precisely those of `CurveTorsorLifting.lift` on $X_\Omega$.

## The two maps

The coordinate powers give smoothness and affineness of $K$ and $W$ from those of $J$. The models in the neutral presentation are smooth. To get their affineness, use `regularNormFibres` for the connectedness of the fixed group and norm kernel over $O$. The neutral inclusions then satisfy `NeutralInclusion.affine` since $X$ is an integral Noetherian curve and the ambient groups are affine.

The presentation supplies smoothness and surjectivity for both maps. `inducedNeutralTori` supplies the torus conditions over $O$ for each source, target and full kernel. Apply `geometric_lift` once to the norm and once to the differences. In each case the result consists of a bundle for the source group and an equivariant map to the given bundle along the pulled-back homomorphism.
