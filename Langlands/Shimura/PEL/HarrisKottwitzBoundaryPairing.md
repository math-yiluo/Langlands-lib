# The tangent subspace in the reduced dual

Let $M$ be a Dieudonné module over a perfect field $k$ of characteristic $p$, with an integral Witt basis. Let $h$ identify its Witt dual with $M$ and suppose its rational extension $H$ satisfies $F H = p H \Phi$ for dual Frobenius $\Phi$. These are the relations of the integral and rational polarization operators.

`dualReduction` reduces integral functionals in the dual basis. Lifting each coordinate proves surjectivity. The matrix of `boundaryForm` is obtained by reducing the entries of $(x,y)\mapsto x(h y)$. Expanding both lifts in the dual basis proves the evaluation formula. Testing the pairing against lifts of the inverse images under $h$ of the basis vectors proves injectivity, and equality of dimensions gives `boundaryDuality`.

For $x$ integral on $FM$, the functional $\Phi^{-1}x$ is integral by `dualF_mem_upper`. Its image under $H$ has Frobenius equal to $H(px)$. Since `upperLift` extends to $px$, its image under $h$ lies in $FM$, as seen by comparing coordinates after passing to the fraction field. Every tangent vector comes from such a lift by `boundary_surjective`. Each lift vanishes modulo $p$ on $FM$, proving `boundary_isotropic`.

With the additional hypothesis that the number of basis vectors equals twice the tangent dimension, `boundaryTangentPair` packages this isotropic inclusion of the dual of $M/FM$ and the perfect pairing for use in `TangentPair.det_sum`.
