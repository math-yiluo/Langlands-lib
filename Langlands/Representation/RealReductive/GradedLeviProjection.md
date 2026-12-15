# Projection to degree zero

Let $i$ embed a complex Lie algebra $M$ into $L$ with image the kernel of $\operatorname{ad} T$. The internal construction `RealGrading.leviProjection` gives a Lie homomorphism from the nonnegative subalgebra to $M$, as needed for the projection of a theta-stable parabolic. The map retracts $i$ and its kernel has image the strictly positive part in $L$.

For $X$ of nonnegative degrees there is a unique $Y$ in $M$ with $X-iY$ in the positive ideal, by the direct sum of degree zero and positive degrees. Define the projection by this property. The ideal is a subspace, giving linearity by uniqueness. Expanding the difference of the brackets into two brackets involving the ideal gives bracket compatibility. Any Lie automorphism fixing $T$ preserves the positive ideal. If its restriction along $i$ is given by a map on $M$, applying the automorphism to the defining difference proves equivariance for that map.
