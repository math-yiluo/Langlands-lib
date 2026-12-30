# Proof of the finite centre criterion

`criticalCenter` restricts the determinant homomorphism to the centre.
Its image is finite because sign vectors form a finite group. For the
kernel, `finiteOfKernel` uses a finite set of parameters whose images
contain every central element of trivial determinant.

In the regular case `standardRow` places the given word in the prescribed
summation set. Thus one raw sign vector reflects all doubled blocks.
`planeBlocks` provides determinant coordinates and rotations. Write a
central element of trivial determinant as a rotation. A lift of the
reflecting vector conjugates that rotation to its inverse. Injectivity
of the rotation coordinates makes every coordinate a square root of
unity, giving a finite set of parameters.

In the other cases the determinant kernel is the identity component,
which the rank-one cover parametrizes by \(\mathrm{SL}_2(\mathbb C)\).
If \(x\) maps to a central element, each commutator \([x,y]\) lies in
the central kernel of the cover. Consequently \(y\mapsto[x,y]\) is a
homomorphism to the centre. The perfectness theorem
`Matrix.SL2.commutator_eq_top` makes this homomorphism trivial.
Thus \(x\) itself lies in the centre, which Mathlib identifies with the
square roots of unity. Finally `rankOneCover` applied to the same map
gives the asserted block and exponent in each barred realization.
