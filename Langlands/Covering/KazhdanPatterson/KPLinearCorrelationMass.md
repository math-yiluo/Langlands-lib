# Mass of the archimedean correlation transform

For a family of complex coefficients $b(x,g)$ and a parameter measure $\rho$,
`kpArchCorrelationMass` integrates the real part of the transform of
$\phi^* * \phi$ against $\rho$ and embeds the result in $\mathbb C$.
The convolution and transform use the same Haar measure on the infinite adelic
general linear group.

For $b(g)=\langle v,\pi(g)v\rangle$ in a continuous unitary representation,
`kpArch_correlation_coeff` moves the inner product through the integral and
uses `integrated_correlation` to identify the transform with
$\|\pi(\phi)v\|^2$. For a unit vector, Cauchy–Schwarz then bounds
$|\langle v,\pi(\phi)v\rangle|^2$ by this real part (`kpArch_coeff_sq_le`).
The operator $\pi(\phi)$ may move $v$ out of its line.

`kpArchCorrelationMass_unbounded` assumes this pointwise bound, normalization
at the identity, joint continuity of $b$, and integrability of the real parts
for every test. Its parameter space is first countable, locally compact and
Hausdorff with Borel measurable structure, and the locally finite measure has
compact sets of arbitrarily large finite measure. Continuity under the integral
over the compact support of $\phi$ gives measurability of the squared transform.
Domination gives its integrability. Applying `kpArchSpectralMass_unbounded`
and integrating the pointwise bound yields, for every $R>0$, a test whose
correlation mass has modulus greater than $R\|\phi\|_1^2$. This supplies an
internal criterion for the signed test construction. Identification of such a
mass with an orbital functional requires a separate formula.
