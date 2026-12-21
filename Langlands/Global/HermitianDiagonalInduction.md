# Reduction of finite covolume to the anisotropic case

`IsAnisotropicDiagonal` means that a rational vector $x$ with
$P(x,x)=0$ must be zero. For a finite dimensional rational division
algebra with involution of the second kind, suppose that the rational
isometries of every anisotropic diagonal form with symmetric unit
coefficients have finite adelic covolume. Then
`hasFiniteHaarDomain_diagonal_of_anisotropic` gives the same conclusion
for every diagonal form with symmetric unit coefficients, and
`finitePlaneStabilizers_of_anisotropic` gives finite covolume for the
stabilizers at all rational levels in its extension by a hyperbolic plane.

The proof is a strong induction on the number of diagonal coordinates.
For an isotropic form of rank $n$, `exists_hyperbolic_splitting` produces
an extended frame with block of rank $n-2$ and
`hasFiniteHaarDomain_diagonal_of_plane` transfers finite covolume from
this frame. If the block is empty, use `hasFiniteHaarDomain_purePlane`.
Otherwise `hasFiniteHaarDomain_plane_of_stabilizers` reduces the problem
to all rational level stabilizers. At zero, `hasFinitePlaneStabilizerVolume_zero`
uses the block itself. At a nonzero symmetric level $i$,
`hasFinitePlaneStabilizerVolume_of_ne_zero` uses the block with the extra
coefficient $-i$, a symmetric unit. Both have smaller rank. The same two
level reductions applied once more give the stabilizer conclusion.
