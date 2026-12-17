# Pointwise bounds for intertwining operators on imaginary lines

`HasImaginaryExpansionPointBound F P ψ b D` says that for each fixed point $g$ the evaluations
$$
\sum_i b_i(ix)\psi_i(g),\qquad ix\in D,
$$
are bounded uniformly in the real parameter $x$. The bound may depend on $g$. This is the pointwise form of the imaginary boundary estimate used for contour shifts. Its derivation uses the finite target expansion and the isometry in `intertwiningImaginaryIsometry`.

## From the Gram identity to evaluation

`exists_bound_on_gram_level` considers a finite complex matrix with quadratic expression $q(c)=\sum_{i,j}c_i\overline{c_j}H_{ij}$ that vanishes only at the origin. For the linear functional $f(c)=\sum_i c_i p_i$, the ratio $|f|^2/|q|$ is continuous on the compact unit sphere. Normalizing a nonzero vector and cancelling the square of the scaling factor gives a bound on $|f|$ when $q$ has a prescribed value. The zero vector is handled separately, covering also the empty family.

For a standard parabolic family with a Weyl conjugation, compatible source and target compact data at a common maximal compact subgroup, and the stated smoothness and closed representation hypotheses, `hasImaginaryExpansionPointBound_of_independent` uses compatible measures and coordinates related by the real Weyl map. For a square-integrable induced source and a meromorphic expansion in independent square-integrable target forms agreeing in the sufficiently regular chamber, `inducedInnerProductGram` identifies the zeros of the target Gram form with linear relations. The imaginary isometry fixes its value at the source norm squared. Applying the finite estimate with $p_i=\psi_i(g)$ proves the bound. `hasImaginaryExpansionPointBound` removes independence by passing to a spanning subfamily and recombining the coefficients on the original domain.

## Imaginary twist and continuation

`StandardParabolicFamily.hasBoundedImaginaryContinuation_intertwiningOperator` takes an automorphic source obtained from a square-integrable induced form by a fixed imaginary twist $iy$. The parameter line must be transverse, eventually regular to the right, and carry the imaginary axis into the imaginary parameter space. For every fixed adelic $g$ the resulting scalar function admits a meromorphic continuation from a right half-plane, analytic and uniformly bounded on the imaginary axis.

The proof uses `MainTermFamily.intertwiningSquareIntegrableExpansion` for the untwisted source. Evaluating the expansion at $\lambda+iy$ gives the twisted integral after multiplication by the target height power of $w(iy)$ at $g$. This factor cancels the extra negative height in the definition of the operator. Its norm is independent of the line parameter. The translated expansion supplies the scalar meromorphic model for `intertwiningOperator_lineTrace`. Its domain contains the imaginary axis since the shift is imaginary. The evaluation bound there follows from the preceding Gram argument.
