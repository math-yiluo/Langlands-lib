# The adelic determinant weight of a cyclic norm character

`exists_normKernelCharacter_of_completion` compares the norm on the completed
tensor with the norm of the given cyclic local extension. The tensor is a field,
so there is a unique upper place. The local character with the transported norm
kernel determines a global character via `cyclicNormKernelCharacterAtPlace`.
The norm image contains the degree powers of all idele classes. Thus the
character takes values in roots of unity and `finiteOrderCircleCharacter` gives
its circle-valued realization.

`adelicClassDeterminantWeight` composes the class character with the adelic matrix
determinant. The finite-place formula follows from the determinant of local
insertion. Principal determinants have trivial idele class, and the image of
the connected positive torus in the finite group of roots of unity is trivial.
For a regular restricted rational matrix, the centralizer determinant is an
idele norm by `exists_ideleNorm_eq_det_of_commute_restriction`. These give the
two triviality properties used by the weighted trace formula.
