# The geometric kernel and the two quotient coordinates

Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations*, §4.2, uses the quotient by the center
of the derived group. Such central points have trivial adjoint image
and come from the simply connected derived cover. This module isolates
the corresponding test on tori and proves that it suffices for the
integral extension in `QuotientCoordinates`.

`MapsKernel` tests a comparison of cocharacter lattices on roots of
unity. The fields may differ. A homomorphism of groups of units
specifies how to compare the roots. Whenever the evaluation maps to
one in the quotient torus, the corresponding point must map to one
under the adjoint torus map and belong to the image of the simply
connected torus. These are hypotheses of `existsUnique_of_mapsKernel`.

If a cocharacter maps to a multiple of \(n\), its evaluations on
\(\mu_n\) map to one. The first kernel condition immediately gives
divisibility by \(n\) of the adjoint cocharacter, by the evaluation
criterion for a split torus.

For the second coordinate, split the projection onto the torsion-free
quotient of the algebraic fundamental group, which is free of finite
rank. Projecting and then applying the section gives an endomorphism
of the cocharacter lattice killing the coroot image. Realize it by a
geometric torus homomorphism. Its composite with the simply connected
torus map is zero by testing on cocharacters. The second kernel
condition therefore gives trivial evaluation on \(\mu_n\) for the
endomorphism applied to the cocharacter. The same divisibility
criterion, followed by projection, gives divisibility in the free
quotient. The two divisibilities give a unique joint extension, so
the choice of section has no effect on the answer.
