# Sections with values in a fixed subspace

For a Hilbert fibre $F$, a subspace $H$ of $L^2(X,\nu;F)$ and a closed subspace $S$ of $F$, `kpFibreSections H S` is the kernel on $H$ of the pointwise orthogonal projection onto $S$ minus the inclusion. Its vectors are precisely the sections with values almost everywhere in $S$. The kernel is complete when $H$ is complete. If $S$ and $T$ are orthogonal, the corresponding section subspaces are orthogonal by the integral formula for the inner product.

`kpFibreSections.inclusion` takes values in $L^2(X,\nu;S)$. Composing pointwise with the inclusion of $S$ recovers the original section almost everywhere, proving injectivity.

`kpOnInvariant` restricts an action to an invariant subspace. It preserves the inner product for an isometric action and has continuous orbits if the original action does. For actions on $H$ given pointwise by actions on $F$ preserving $S$, `kpFibreSections.stable` proves invariance of the section subspace. The inclusion intertwines these restricted actions almost everywhere. Thus `kpFibreSections.pointwise` supplies a model to which `IsKPGeneratedBy.pointwise` applies when the actions preserve inner products and the section space is complete.
