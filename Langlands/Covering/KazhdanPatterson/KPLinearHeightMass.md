# Mass of normalized height sections

Let $G$ be the infinite adelic general linear group and $H:G\to\mathbb R$
a continuous height admitting continuous left shifts $H(a(t)g)=t+H(g)$.
Take a continuous map $k:X\to G$ from a compact first countable Hausdorff
space with a Borel probability measure. The section `kpHeightSection` is
$$b((x,s),g)=\exp(H(k(x)g)/2)\exp(-2\pi i s H(k(x)g)).$$
The normalization models the square root of the modulus when $H$ is the
logarithm of the rank-two Borel modulus.

For every smooth compact kernel $\phi$, `kpHeightSection_plancherel` proves
square integrability of its transform on $X\times\mathbb R$. Left Haar
invariance turns the transform into `kpHeightFourier` of the family
$f_x(g)=\phi(k(x)^{-1}g)\exp(H(g)/2)$. Its supports lie in the compact
product of the image of $k$ and the support of $\phi$. Hence
`kpHeightFourier_plancherel` identifies `kpArchSpectralMass` with the
integrated squared norm of the real height densities of the $f_x$.

If $H(k(x))=0$ for every $x$, the section is normalized at $g=1$.
The sets $X\times[0,B+1]$ have measure greater than $B$ for positive $B$.
Thus `kpArchSpectralMass_unbounded` gives `kpHeightSection_unbounded`,
the unboundedness relative to the squared Haar $L^1$ norm that is used
in constructing signed tests. The argument is internal and does not
identify the resulting mass with a geometric distribution.
