# The real tensor factor of a Harris summand at finite level

`quotientLevelSummandTensorEquiv` gives a tensor model for the vectors fixed by
a compact open finite-adelic level \(J\) in an irreducible summand \(P\) of the
right regular representation on the compact rational quotient. The ambient
group is the product of the real norm-one and finite adelic groups. The
quotient measure is compatible with counting on the discrete rational
subgroup and product Haar measure whose finite factor gives \(J\) volume one.

The first tensor factor is a supplied closed irreducible real Hilbert
subspace \(W\) of \(P\), with a unit vector \(w_0\). The second factor is the
multiplicity space of vectors \(T(w_0)\), for bounded real intertwiners \(T\)
from \(W\) into the \(J\)-fixed part of \(P\).

The ranges of the intertwiners from \(W\) span a dense subspace of the adelic
summand by irreducibility for the two commuting actions. Orthogonal projection
transfers this density to the closed level-fixed subspace. The multiplicity
space there is finite-dimensional by
`finiteDimensional_levelFixedMultiplicitySpace`, which uses compactness and
the normalized product measure. Tensor evaluation sends \(w\otimes T(w_0)\)
to \(T(w)\) and is bijective. The
equivariance lemmas identify the real action with its action on \(W\) and a
commuting operator preserving the level-fixed subspace with its action on
the multiplicity factor.

For a subgroup of the real group, the multiplicity space has trivial
action. `quotientLevelSummandFiniteTensorEquiv` therefore restricts
tensor evaluation to the finite vectors on the real factor tensored
with the entire level multiplicity space.
