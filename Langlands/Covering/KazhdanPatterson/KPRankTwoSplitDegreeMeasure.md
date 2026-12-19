# Degree measure for the split diagonal quotient

For the determinant-norm-one diagonal group $Z$ of adelic $\mathrm{GL}_2$ and its rational subgroup $\Lambda$, `diagonalQuotientDegree` sends a class in $\Lambda\backslash Z$ to the logarithmic norm of the first diagonal entry. The product formula makes this well defined. This coordinate isolates the unbounded direction of the diagonal in the split orbital integral.

The map is continuous and has the diagonal flow as a section after projection. The inverse image of a compact set $S$ is the projection of the product of the flow over $S$ and the compact set of degree-zero representatives from `exists_compact_diagonal_reduction`. Thus it is compact.

Let $\nu$ be compatible with an ambient measure on $Z$ and counting measure on $\Lambda$ in the sense of `QuotientIntegration.IsCompatible`. Its pushforward along the degree is finite on compact sets by the compactness just proved. It gives positive mass to nonempty open sets by continuity and surjectivity. Right translation by the flow induces addition on the real line, so the pushforward is translation invariant. Uniqueness of Haar measure gives

$$
  d_*\nu = c\,dt, \qquad c=\nu(d^{-1}((0,1]))>0.
$$

`splitDegreeFactor` records $c$ as a nonnegative real. `integral_diagonalQuotientDegree` gives the corresponding integrability and integral formula for the pullback of any Lebesgue integrable complex function. This calculation keeps the chosen quotient normalization in the split contribution.
