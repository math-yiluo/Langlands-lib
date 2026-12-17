# Level smoothing on the canonical linear cuspidal space

`schemeAssembly` realizes the product of the infinite and finite adelic
matrix groups in the group scheme coordinates used by the canonical
right regular action. It composes the inverse adelic splitting with the
inverse of the matrix realization of the adelic points. Its kernel is
trivial, so the fiber sum of a smooth compactly supported archimedean
function and a finite Schwartz–Bruhat test is their tensor in these
coordinates. `linearFiber_test` obtains the adelic test property from
`isAdelicTestFunction_adelicTestTensor`.

`linearLevelSmoothing` proves the Hilbert–Schmidt hypothesis for the
canonical cuspidal subspace in the spectral moment argument. The
archimedean scaled power family must have smooth initial function. The
proof uses `levelSmoothing_of_fiberSum` with normalized indicators of
compact open finite levels. For each indicator the operator supplied on
the subspace agrees with the compression of the integrated action of
this tensor. Indeed, its values already lie in the subspace and the
orthogonal projection fixes them. The trace class theorem for canonical
cuspidal compressions therefore gives the Hilbert–Schmidt estimate.

`archLinearPower_smooth` verifies smoothness for each of the linear powers
used over a totally complex field by multiplying their smooth local
inputs. These results specialize the general fiber integration argument
to the linear side of the spherical transfer problem.
