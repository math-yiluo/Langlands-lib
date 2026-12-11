# Finite trace cylinders and kernel fibers

`exists_finiteTwistTraceCylinders_orderKernelMass_eq` enlarges the exceptional
set of a matching pair of finite cylinders to include the places where the
chosen local intertwiner fails to preserve the completed order or to
intertwine the involutions. At the other places, the intertwiner carries the
order intersection in the twisted norm-multiplier kernel to the original one
and preserves its trace-normalized mass.

For a cylinder witness `C`, `C.kernelHaar` and `C.twistKernelHaar` give each
finite adelic kernel order cylinder the product of its local trace masses at
the exceptional places. The right-coset fiber in a matching cylinder then has
mass equal to the product of the local kernel congruence masses at those
places. These masses are positive and finite by compact openness.

For ambient finite product measures with a common convergence factor, residue
one, and normalized order masses one outside the exceptional set, each
matching cylinder has mass equal to its kernel fiber mass times
`C.centralMassFactor`. The factor is the product over the exceptional places
of the local convergence factors times the central trace ball masses. The
split exponential volume formula gives this factor on each group, and the
central trace ball masses agree under Hermitian twisting. The factor is
positive and finite when the exceptional convergence factors are nonzero.
