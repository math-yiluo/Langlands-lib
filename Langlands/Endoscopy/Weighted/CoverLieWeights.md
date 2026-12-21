# Strict bounds on the character lattice

`CoverDifferential.torus_bound` is a root datum estimate for comparing
exponential series on the simply connected derived cover. Fix a split maximal
torus of a simply connected group over an ultrametric field. Assume a prime
$p$ has norm less than one and is larger than the Lie dimension plus one.
If the values of an additive map on all roots have norm strictly less than
$R>0$, then its values on all characters satisfy the same inequality.

By the integral coroot criterion the coroots span the cocharacter lattice.
The Weyl norm of a character is fixed by the Weyl group, so it pairs to zero
with every coroot. Perfection of the pairing gives zero Weyl norm. Each
Weyl translate differs from the original character by an element of the root
lattice. Summing shows that $|W|$ times the character lies in that lattice.

The character lattice has rank equal to the torus Lie dimension, which is
bounded by the ambient Lie dimension by injectivity of the inclusion on
tangents. Apply the finite integral representation bound of
`CentralProjection.isogenyDenominator` to the faithful Weyl action. This
shows $p$ does not divide $|W|$, hence the norm of $|W|$ is at least one.
The characters with values in the open ball form a subgroup by the
ultrametric inequality. This subgroup contains the root lattice, and the
bound on $|W|$ gives the conclusion.
