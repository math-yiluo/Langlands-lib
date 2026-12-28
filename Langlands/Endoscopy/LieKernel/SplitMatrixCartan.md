# The diagonal summand of the Weyl formula

`diagPt` denotes $D(p,s)=\operatorname{diag}(p,s)$ in Lie coordinates. For
$c\ne d$, the [centralizer calculation](SplitMatrixSplit.md) makes diagonal
insertion a linear equivalence `diagEquiv` from $F^2$ to the Lie centralizer
of $D(c,d)$. The trace pairing pulls back to the ordinary dot product. Transport
of self-dual measure along this isometry and the product formula `selfDualPi`
identify `P.dZ` with the image of $\lambda\otimes\lambda$, where $\lambda$ is
the self-dual measure for multiplication. Both directions are continuous by
the module topologies. `integral_dZ_diag` gives the corresponding change of variables.

`exists_cartans_point` replaces the representative of a prescribed regular
centralizer class in a `Cartans` family with the prescribed point. Composition
and inversion of the conjugating elements prove coverage and uniqueness for
the new family.

Suppose that $\phi(y)\ne0$ implies regularity of $y$ and rational conjugacy of
its stabilizer to that of $D(c,d)$. If $y$ lies on the Cartan of a representative,
`RegularCartan.torus_eq_of_regular` identifies their stabilizers. Uniqueness of
representatives then kills every other summand in `Kernel.WeylSum`. With $D(c,d)$
chosen in the family, `weylSum_diag` identifies the value as

$$
 \frac12\int_{F^2} \phi(D(p,s))\,d\lambda(p)\,d\lambda(s),
$$

using [the rational Weyl order](SplitMatrixCoordinates.md).
