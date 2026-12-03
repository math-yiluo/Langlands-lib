# Power-series coordinates on a complete discrete valuation ring

Let $A$ be a complete discrete valuation ring with coefficient field
$k$ mapping isomorphically to its residue field. For a uniformizer
$\pi$, adic evaluation gives a $k$-algebra map $k[[X]]\to A$ sending
$X$ to $\pi$. It is surjective by the complete-ring lifting theorem,
since the image of $(X)$ is the maximal ideal and the coefficient
field maps onto the residue field. Each nonzero power series is a unit
times a power of $X$, so its image is nonzero. This is the equivalence
in `exists_powerSeriesAlgEquiv_of_completeDVR`.

The completion of a discrete valuation ring is again a discrete
valuation ring and has the same residue field. Accordingly,
`nonempty_completionPowerSeriesAlgEquiv` identifies the completion with
a power-series algebra over $k$ whenever the residue field is rational
over $k$. [Stacks Project, Tag 0C0S](https://stacks.math.columbia.edu/tag/0C0S)
