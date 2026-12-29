# Changing the two finite sums

`ordinaryAt_change` is a pointwise step for two compatible triples of Fourier data. Let $y$ be the row in $H$ and $z$ the regular column in $G$. Assume the kernel change statement, equivariant change maps $\tau,\sigma$ satisfying the character pairing equations, equivalence of the image conditions under $(\sigma,\tau)$ at this row, and the stated factor change on its image pairs. Suppose $y$ and every rational member of its stable class have a common quasi-split image $w$ in $S$. The old comparison for every choice of representatives at $(\sigma y,z)$ implies the new equality for the given representatives at $(y,z)$.

Choose normalizations for both sets of data and write $\kappa_G,\kappa_H$ for their ratios. By `b_eq_of_image` the toral constants agree on an image pair, comparing each with the constant on the target Cartan of a diagram via `CompatibleAt.b_eq`. Likewise `b_eq_of_common_image` identifies the constants at two $H$ points with the same quasi-split image. Apply both facts to the old and new data.

In the first sum each $X_i$ is an image of $y$, so $\kappa_G(X_i)=\kappa_H(y)$. In the reverse sum each $Z_k$ maps to $z$, while each $Y_j$ shares $w$ with $y$. Hence $\kappa_H(Z_k)=\kappa_G(z)$ and $\kappa_H(Y_j)=\kappa_H(y)$. Applying `iHat_change_ratio` term by term thus extracts the same scalar

\[
 t=\kappa_G(z)/\kappa_H(y)
\]

from both sums. Denote the remaining sums by $L,U$. They use the original factors and old kernels evaluated at $(\tau X_i,z)$ and $(\sigma Y_j,Z_k)$ respectively.

Move the representatives $X_i,Y_j$ by $\tau,\sigma$ and keep $Z_k$ and their class representatives unchanged. The image equivalence and `stable_map_iff` justify `move_representatives`, so the old comparison applies with exactly these indices and unchanged class weights. The changed factor in the first sum gives

\[
 \gamma_P\left(\frac{\gamma_{P'}\gamma_Q}{\gamma_P\gamma_{Q'}}L\right)=\gamma_Q U.
\]

Clearing the nonzero Weil factors yields $\gamma_{P'}(t L)=\gamma_{Q'}(t U)$. This argument does not select an element from either finite image fibre.

In the separate case where **no** pair admits `ImageAt` in $S$, `ordinaryAt_of_no_image` uses the target of any putative diagram to rule out every image pair in $G$. The index types of $X$ and $Z$ are then empty, so both sums vanish for any supplied representatives.
