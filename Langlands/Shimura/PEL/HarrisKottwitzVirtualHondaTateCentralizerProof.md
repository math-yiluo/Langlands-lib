# Scalar extension of the commutant

`virtualFieldCentralizer` proves `VirtualFieldCentralizerStatement`.
The tensor product of the inclusion of the rational centralizer with
$L$ is injective by flatness. Its image is the centralizer of the elements
$1\otimes\rho(a)$ by Mathlib's centralizer formula for the right tensor
factor. Injectivity of $\psi$ makes membership in this centralizer
equivalent to commutation of the image with every $f(a)$.

Restrict the composite to the target centralizer. For surjectivity,
an element there commutes in particular with $f(g)$, so by hypothesis
it lifts through $\psi$. The equivalence just proved lifts that preimage
to the extended rational centralizer. The resulting isomorphism has the
stated formula on pure tensors by construction.
