# The ordinary class sum as a stable integral of a Lie section

`LocalOrbitSectionStatement` compares the ordinary orbital sums in the full
Levi construction with the stable integral in `ReductiveLieOrbit.orbital`.
This is an internal step in the value formula of `LaurentHalfStatement`.

Take a connected reductive group $G$ over a nonarchimedean local field $F$,
an integral model $B$ and relative Lie schemes $U$ for the model and $W$ for
$G$. Fix a rational Lie vector $x$ with a `LocalOrbit` for the identity
embedding of $G$. The latter supplies a finite set of rational classes
in the geometric orbit, transporters and closed stabilizers. Suppose that
$i:T\to G$ represents the element centralizer of $x$, and that
$\varphi:T\simeq J$ identifies $T$ with an affine torus $J$.

There is an identification $j$ of $J$ with the stabilizer of the section
`lieSectionEquiv W x`. The rational classes of that section over the
separable closure are finite (`LieSection.FiniteClasses`). Together these
data give a `ReductiveLieOrbit` by `LieSection.ofTangent`, using $B,U,W$,
the given section and the separable closure with its spectral norm topology.

For every Haar measure $dt$ on $T(F)$ the image $dt'=\varphi_*dt$ is Haar.
For any parabolic data, real projection and additive Haar measure allowed by
`LocalOrbit.data`, take any system of measures on the rational classes whose
stabilizer measures come from $dt$ via topological group isomorphisms.
Then `LieSumData.unitOrbitalSum` for these measures equals the stable orbital
integral of the section with measure $dt'$. Both sides use the lattice unit
and the integral subgroup of $B$ to normalize the ambient measure. The
identity involves no discriminant, Arthur weight or convergence assertion.
