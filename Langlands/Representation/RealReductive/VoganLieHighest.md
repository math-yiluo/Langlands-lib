# Highest vectors in invariant subspaces

`LocallyFinite` requires each vector of a complex Lie algebra module to lie
in some finite dimensional invariant subspace. For an abelian subalgebra
$H$ and $X\in H$, `IsHighest` describes a nonzero simultaneous $H$-eigenvector
annihilated by all root spaces whose weights have positive real part at $X$.
`highest_of_stable` produces such a vector in any nonzero invariant subspace
of a locally finite module.

The argument adapts the extremal eigenspace method of
`Langlands.Algebra.FiniteDimensionalLieHighestWeight` to vectors and to roots
selected by real part. Intersect a given nonzero invariant subspace with a
finite dimensional invariant space containing one of its nonzero vectors.
On this intersection, use an eigenvalue of $X$ of maximal real part. Its
eigenspace is stable under the abelian algebra $H$, so Lie's theorem gives a
common eigenvector there. A root vector of weight $\alpha$ moves that vector
into the eigenspace with eigenvalue increased by $\alpha(X)$. If the increment
has positive real part, maximality forces the image to vanish. Taking the sum
of these root spaces gives the claimed annihilation.

For a finite dimensional algebra with a split Cartan $H$ and real regular
$X$, `IsHighest.mem_centralSpace` locates the vector in the joint central
eigenspace at the parameter $\mu+\rho(X)$. It applies
`highestWeightVector_center` and `highestWeightParameterCharacter_eq_verma`.
