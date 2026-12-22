# Diagonalizing rational representatives in a local Levi

`LocalLevi.Diagonalizes` records a choice of geometric Levi element $m$
carrying the scalar extension of a rational Lie vector $x$ to a vector
in the pinned torus with prescribed character differentials $X$.
`LocalLieFamily.diagonalizes` extracts such an element for each rational
representative and each toral lift of its parameter.

For $X$ regular in the ambient root datum, `Diagonalizes.chart` identifies
the Levi centralizer with a maximal torus $T$. The Weyl unit condition and
the nonvanishing of the Levi root values give the full centralizer of the
diagonal vector. The toral conjugation theorem then supplies $T$ and the
isomorphism over the separable closure induced by the same $m$. Pulling
the pinned characters back along this isomorphism gives the toral chart
by `conjugateToralChart`.

`Diagonalizes.ambient` applies the same centralizer argument in the
ambient group. Naturality of conjugation and of Lie scalar extension
identifies the diagonal vector there with the image of the Levi diagonal
vector. Compatibility of the pinned character lattices gives the prescribed
ambient coordinates, so ambient regularity applies.

Consequently `LocalLieFamily.uniform_lattice_pow` specializes the uniform
lattice theorem of `CommutingJet` to each point of the family. For a fixed
point and a scalar of valuation strictly smaller than that of one, all
sufficiently high powers preserve the integral locus of conjugates under
perturbation by that power times a commuting lattice vector. The exponent
bound is uniform over the compatible valued field extensions in the theorem.
