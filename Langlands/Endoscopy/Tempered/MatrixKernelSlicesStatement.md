# Incidence and the regular slice formula in the Lie kernel

`Langlands.Endoscopy.Tempered.MatrixKernelSlicesStatement` is a change
of coordinates for the geometric calculation underlying AGIKMS,
Appendix D.4, p. 189. It combines `MatrixIncidentData` with the kernel
normalizations of `KernelRowCoordinatesStatement`. The two cases of
`ClassicalIncidentChoiceStatement` supply the matrix input for even
special orthogonal and unitary Lie algebras.

The matrix data give a commutator operator $d$ and frames $C$ for the
centralizers at the indicated nilpotents. Suppose a topological group
isomorphism $b$ and a continuous linear equivalence $L$ intertwine the
actions. Require $L$ to preserve the Lie bracket and identify the kernel
pairing with $\beta=c\beta_0$, and require the group chart to correspond
to a matrix exponential chart. The kernel row consists of distinct
regular orbits with separable annihilating polynomials in the matrix
model. Their images cover one nonempty invariant fiber.

The discriminants are then nonzero. There are positive masses $a_j$ for
the stabilizers in the intrinsic Cartan coordinates with the kernel's
self-dual measures. They work simultaneously for all of the following
nilpotent data. The representatives $Y_r$ lie in distinct orbits, the
matrix representatives $LY_r$ satisfy the nilpotent predicate, and the
matrix orbital integrals for the transported group Haar measure agree
with the regular germ distributions on pulled back tests. The regular
dimension must agree with the matrix dimension parameter. For each $r$
assume a compact open additive subgroup $M$ self-dual modulo the kernel
of $d(LY_r)$ for $\psi\beta(\cdot,d(LY_r)\cdot)$. Its volume in the
self-dual measure for $\psi\beta$ divided by the frame Haar volume of
$C(LY_r)^{-1}M$ must be nonzero and give the nilpotent stabilizer mass.

For a unit $s$ with $|s|<1$, there is a unique index $J(r)$ such that
$Y_r$ is in the closure of the union of the rational orbits of
$s^{2n}X_{J(r)}$ for $n\ge 0$. For every choice of extra weights $w_j$,
the row with weights
$|D(X_j)|_F^{1/2} a_j w_j$ has regular slice coefficients $w_{J(r)}$.
This is the `KernelRows.MassSlices` conclusion and uses the same $J$
for all weights. Existence of the coordinates, coverage of the fiber and
the nilpotent measure normalization remain hypotheses.
