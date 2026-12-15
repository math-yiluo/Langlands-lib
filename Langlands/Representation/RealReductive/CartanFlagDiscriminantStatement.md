# The negative flag minor and the Weyl discriminant

`Langlands.RealReductive.CartanFlagDiscriminantStatement R` concerns a root frame of a θ-stable Cartan, a separating functional $f$ on its labels, and a gallery ordering the initially positive roots. Let $T$ be an invertible complex-linear operator upper for the corresponding real grading. Suppose its graded map is the complex adjoint action of an element $g$ of the Cartan subgroup. Write $\chi_i$ for the root characters of $g$ in gallery order.

The principal minor of $T$ on the positive indices and the principal minor of $1-T^{-1}$ on the negative indices are respectively

$$Q=\prod_i\chi_i,\qquad F=\prod_i(1-\chi_i).$$

Here the latter minor is `flagMinor`. The identity relating their sizes is

$$|F|^2=|D(g)|\,|Q|,$$

where $D$ is the Weyl discriminant. This internal consequence of the Cartan root product and triangular determinants requires no regularity assumption. It gives the determinant of the negative block appearing in the linearization of a flag condition.
