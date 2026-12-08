# Scalar cokernels of free modules and their reductions

Scalar extension carries a scalar cokernel to the cokernel of the
image scalar. The map on tensors sends multiplication by \(r\) on
the module to multiplication by its image on the coefficient ring,
and scalar extension preserves cokernels by its adjunction with
restriction.

If \(r\) divides \(s\), reducing by \(s\) and then by \(r\) gives the
original quotient by \(r\). A homomorphism killed by \(r\) is killed
by \(s\), so the two successive cokernel properties give this
identification.

On a product of copies of the ring, the coordinatewise quotient
map is surjective, with kernel the image of scalar multiplication.
The quotient by this kernel is the product of copies of the principal
ideal quotient. `basisCokernelIso` transports this identification
through a finite basis.
