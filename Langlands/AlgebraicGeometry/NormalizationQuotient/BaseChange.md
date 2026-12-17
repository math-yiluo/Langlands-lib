# Two base change comparisons for the normalization quotient

`isIso_of_affine_support` concerns a quasi-coherent module $N$ on $X$ and
morphisms $X\xrightarrow{i}Y\xrightarrow{f}S$ with $i$ and $fi$ affine. It
shows that the canonical direct image base change map for $f$ and a module
isomorphic to $i_*N$ is invertible for any cartesian square over $S$.

The proof pastes the given square vertically with the pullback square of $i$.
`pushforwardSquare_vert` checks compatibility of the direct image composition
isomorphisms on sections. Taking adjoints gives `pushforwardBaseChange_vert`.
This identity expresses base change for the composite in terms of base change
for $f$ on $i_*N$ followed by the direct image of base change for $i$, up to
composition isomorphisms. The comparisons for $i$ and $fi$ are invertible by
the affine base change theorem. Cancellation and naturality give the claim.

`quotient_comparison` uses the cartesian square of $\xi$ and
`normalizationBaseChange`. For finite $\xi$ the structure sheaf direct image
comparison is an isomorphism. The adjunction formula identifies its forward
map with `structurePushforwardBaseChange`. Compatibility with the structure
map and preservation of cokernels by pullback give the quotient isomorphism.
The formula for its composite with the pulled back cokernel projection follows
from the defining equations of these two cokernel isomorphisms.
