# The Weyl differential of a division unit

Let \(D\) be a finite-dimensional division algebra over a field \(F\) of
characteristic zero. For a unit \(g\), put \(d(x)=gxg^{-1}-x\). Its kernel
is the centralizer algebra. The theorem `isCompl_ker_range_unitAdjointDefect`
proves that the kernel and range are complementary. If \(d(x)=y\ne 0\)
commutes with \(g\), the element \(y^{-1}x\) has adjoint defect \(1\).
Cyclicity of the regular trace makes the trace of every adjoint defect zero.
The trace of \(1\) is \(\dim_F D\), which is nonzero in characteristic zero.
This gives disjointness, and rank–nullity gives complementarity.

`divisionWeylDifferential` is the projection onto the kernel along the range,
minus \(d\). If \(D\) is central and \(g\) is regular, its centralizer has
dimension the reduced degree. The proof chooses a matched regular elliptic
matrix and uses `Corresponds.centralizerAlgebraEquiv` to transfer the known
matrix centralizer dimension. The determinant calculation in
`det_divisionWeylDifferential` then uses
`Langlands.BaseChange.det_projection_sub_of_isCompl`. In the decomposition into
kernel and range, the differential has the identity on the kernel and the
negative adjoint defect on the range. Its determinant is a unit and equals
the characteristic coefficient defining `divisionWeylDiscriminant`.

## Source

Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples
p-adiques*, in Bernstein–Deligne–Kazhdan–Vignéras (1984), pp. 55–56,
ordinary Weyl integration. The determinant calculation implements the
Weyl discriminant on the directions transverse to a regular centralizer.
