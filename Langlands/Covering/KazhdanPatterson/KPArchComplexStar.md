# Radial transfer on the complex local cover

For a complex place of a number field and any positive degree $n$, `complexProjection` maps the local rank-two trace cover to $\mathrm{GL}_2(\mathbb C)$. The complex pairing is trivial, and `kpComplexPlaceKernelCharacter` makes the Steinberg coefficient trivial. The resulting product decomposition in `KPComplexPlaceLocalCover` gives the homomorphic section `complexLift`. Its continuity follows from openness of the power map at the identity and `continuous_lift_of_isLocalHomeomorph`.

At sign one, `complex_star_lift` identifies the corrected star of a rational matrix with the section value at its $n$-th power. Indeed the determinant correction vanishes multiplicatively and all lifts have the same $n$-th power. Centrality of the kernel proves the corresponding conjugation formula. Sign one is the complex coordinate of the reciprocal rank-two family by `kpRankTwoTraceSigns_complex` in even degree, and of the constant family in odd degree.

For a split projection $p$ with section $j$ and a multiplicative character $\chi$ of the kernel, `complexTransfer` is
$$u(e)=\chi(ej(p(e))^{-1})\,\operatorname{radialTransfer}_n(f)(p(e)).$$
For a locally homeomorphic projection of topological groups with finite kernel and continuous section, this preserves continuity and compact support. The kernel is discrete and the projection is proper. The extension is equivariant and restricts on the section to the radial transfer. Hence `integral_triangle_complexTransfer` follows from `integral_triangle_radialTransfer` for biunitary-invariant functions. `complex_star_transfer` evaluates it on every conjugate of the sign-one star in the local cover.
