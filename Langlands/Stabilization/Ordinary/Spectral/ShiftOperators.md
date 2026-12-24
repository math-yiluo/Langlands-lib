# Bounding real parts by shifts of the test

Arthur, *A stable trace formula III*, §4, pp. 44–46, Lemma 4.1, uses a strip
bound uniform in the spectral radius. This module derives a sufficient
condition using integrated unitary representations and the growth criterion
in `OrbitGrowth`.

For a fixed adelic test and direction $v$, `ShiftEstimate` asks for a
rate $R>0$ valid at every radius and every representation in the discrete
support. For each such representation $\pi$ one can choose a sequence of
operators, a constant $C$ and a smoothing factor $b$ nonzero at the label
of $\pi$. The scalar law on the radius of $\pi$ is multiplication by
$$ b(\omega)\sum_{w\in W}\exp(z_\omega(wv))^n. $$
The $L^1$ norm of the new test on the norm-one group of the component of
$\pi$ must be at most $C R^n$.

The norm of an integrated unitary operator is bounded by the integral
of the norm of the test, by the triangle inequality and isometry. If the
character is nonzero, the original integrated operator acts nontrivially
on some vector $x$. Applying the shifted operators to $x$ gives the orbit
sum bound with constant $C\|x\|/(|b(\omega)|\|\pi(f)x\|)$.
`ShiftEstimate.strip` deduces the strip for the character support when the
real multiplier space is complete. `supported_of_shifts` applies the
recursive bound from `RecursiveBounds` to the trace, residual and endoscopic
slices, assuming the parameter maps along transfers take strips to strips.
The existence, scalar laws and integral estimates of the operators are
hypotheses of this reduction.
