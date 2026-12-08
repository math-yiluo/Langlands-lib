# Averaging finite levels on the Harris automorphic Hilbert space

`harrisFiniteLevelAverage` averages the finite right regular action over a compact open
level with Haar probability measure. It is the identity on fixed vectors and has image
in the fixed subspace. It preserves closed invariant subspaces and commutes with the
archimedean right action. A finite test bi-invariant under the level defines the same
integrated operator after precomposition with this average.

The average sends simultaneous archimedean compact-finite and finite adelic smooth vectors
to vectors of the same kind. The compact-finite assertion follows from intertwining with the
archimedean action, and smoothness follows from invariance under the open level.
`mem_closure_finiteSubmodule_levelFixed` applies the average to the canonical finite-vector
approximation in an invariant summand. It gives density with the same finite level fixed
throughout the approximation.
