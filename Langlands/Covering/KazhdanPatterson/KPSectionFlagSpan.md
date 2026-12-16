# Generating Iwahori-fixed vectors by translates of an ordered spherical vector

`Longest.contains_fixed_of_ordered` concerns a canonical tame genuine
principal series. Assume the torus cocycle formula and skew symmetry of its
pairing. Let a spherical model with the prescribed compact splitting satisfy
the spherical recursion with uniformizer of order one. Suppose a vector
fixed by the compact splitting has scalar value function equal to the
model's spherical vector for a compatible lattice character times the
lattice modulus. If the norms of the character coordinates are
nondecreasing, every subrepresentation containing that vector contains the
full `kpLiftedUpperIwahori` fixed space.

The construction uses the Iwahori indicator from `KPSectionLongestVector`.
First, for a group $G$, finite-index subgroup $J$, $J$-fixed vector $d$
and linear functional $f$ with $f(\pi(g)d)=1_J(g)$, any $J$-bi-invariant
function $a$ is realized by
$$
y=\sum_{gJ\in G/J} a(g^{-1})\pi(g)d.
$$
Left invariance makes each summand independent of representatives and right
invariance gives $J$-fixedness of $y$. At $k$ only the coset $k^{-1}J$
contributes, giving $f(\pi(k)y)=a(k)$.

For the integral group, `flagIndex` gives the unique Bruhat permutation of
the residue matrix by the upper Bruhat partition over a field. This is
bi-invariant under `residueIwahori` and returns the specified permutation
on each permutation matrix. The integral splitting maps `residueIwahori`
onto `kpLiftedUpperIwahori`, by the valuation conditions on entries below
the diagonal of a matrix and its inverse.

For a given Iwahori-fixed vector take $a$ to be its scalar values at the
permutation sections, composed with `flagIndex`. Use scalar evaluation at
the identity for $f$. The resulting vector has the same permutation values
as the given vector, hence equals it by `eq_of_scalarValue_permutation` in
`KPIwahoriWeylCoordinates`. This gives `contains_fixed_of_indicator` and
applying `exists_iwahori_vector` yields the assertion for ordered parameters.
