# Nilpotent orbital data for a twisted character germ

`SignedGermData` describes a character germ $\Gamma$ indexed by a single
character. Fix a measure $\nu$ on $H$, a linear map $i$ into a matrix
algebra, a point $z$ and a regular index $r_0$. There are representatives
$x_a,y_j$ in the Lie space for the regular and lower distributions. They
map to nilpotent matrices, $x_{r_0}=z$, and the regular representatives
have pairwise distinct orbits. The distributions satisfy `QuotientOrbital`
for their representatives and $\nu$. Their commutator ranks under $i$ are
$\Gamma.\mathrm{dim}$ and $\Gamma.\mathrm{lowerDim}(j)$ respectively.
No condition on the coefficients is imposed.

`SignedGermOrbitsStatement` uses the setting of `SignedOrbitModulusStatement`
for matrices of size $n+1$ over $E/F$ with $F$ a complete nonarchimedean
local field of characteristic zero. The embedding of $H$ has image the
fixed group of the signed twist, $i$ identifies the Lie space with the skew
subspace for the signed adjoint, and the action is conjugation in these
coordinates. Assume $i(z)$ is the opposite unit shift and $\nu$ is Haar.

For a finite regular family with `SignedGermData`, each regular and lower
term is square homogeneous in the specified dimension. The supports of all
terms other than the regular term at $r_0$ exclude $z$. The commutator rank
at $z$ equals the regular dimension and $\Gamma.\mathrm{regular}(r_0)$ is
a quotient orbital distribution there. For any unitary additive character,
symmetric nondegenerate pairing and additive Haar measure, the regular
terms composed with the associated Fourier transform are linearly independent.

The homogeneity and support formulas come from `SignedOrbitModulusStatement`.
Rank invariance under conjugation separates the lower orbits, so
`SignedOrbitSectionStatement` gives the support exclusions. The final
independence is `Tempered.OrbitalSeparationStatement` on the quotient measures.
These are inputs for compact tests and character comparison. They do not
assert a character expansion or fix the normalization of a regular measure.
