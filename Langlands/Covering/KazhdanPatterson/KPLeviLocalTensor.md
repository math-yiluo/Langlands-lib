# From a multilinear map on global spaces to a local tensor intertwiner

Consider block spaces $W_i\subseteq E_i$ and a target subspace $Z$ of an
inner product space. Suppose each $W_i$ is densely spanned by the images
of a local model and similarly $Z$ is densely spanned by occurrences of an
irreducible model $\pi$. A common group acts on the factors and on the
target through homomorphisms $\beta$ and $\alpha$.
`HasEquivariantBlockMap` requires a continuous multilinear map on the
ambient spaces which is nonzero on the product of the $W_i$, maps that
product into $Z$, and intertwines these actions there.

`HasEquivariantBlockMap.localize` applies when the common group surjects
onto a group $H$ through which the target action factors. Assume a smooth
$H$-action on the algebraic tensor product of the local models which acts
componentwise on pure tensors after pullback. The restriction of $\pi$
to $H$ must be admissible and the target inner product invariant under $H$.
The conclusion is a nonzero intertwiner from that tensor product into
the restriction of $\pi$.

The argument is internal to the multilinear and representation theory of
these spaces. `exists_local_images_nonzero` uses a closed kernel in one
variable at a time. Starting with a nonzero value, it replaces each input
by a vector in the image of a local intertwiner while preserving
nonvanishing. Composition and the tensor product universal property give
an intertwiner into the ambient target space. Equivariance is checked on
pure tensors by lifting an element of $H$ to the common group.

`DenseLocalImages.compress` pairs the resulting nonzero vector against an
occurrence of $\pi$. Such a pairing is nonzero for some occurrence by
density. Irreducibility for the full group makes that occurrence injective,
so the ambient positive form pulls back to a positive form on $\pi$.
As in `KPIsotypicComponentUniqueness`, the mixed pairing gives a map to
the smooth dual, and admissibility identifies that dual antilinearly with
the original space. The composition is linear and nonzero on the chosen
vector. This step does not require irreducibility after restriction to $H$.
