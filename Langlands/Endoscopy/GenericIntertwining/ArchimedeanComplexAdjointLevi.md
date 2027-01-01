# Complex Levi parameters in standard matrix coordinates

In the complex case of AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, §§1.7 and 2.5, one can
record a parameter by its labelled block homomorphisms on the complex
Weil group. The standard representation of the dual group gives the
matrix cocycle needed to form the adjoint action. This module derives
the passage between these descriptions for the parameters in
`ArchimedeanComplexLeviAssembly` and `ArchimedeanComplexEvenAssembly`.

In `ComplexClassical`, `IsBCLeviParameter.adjoint` takes values in
`ClassicalAdjoint.Parameter` at the original level `BC.level`. The map
`bcStandardMap` uses the odd orthogonal standard representation for a
symplectic group and the symplectic one for an odd orthogonal group.
The formula `IsBCLeviParameter.adjoint_apply` evaluates this parameter
as `bcDualMatrix` on the given GL coordinates and the residual standard
matrix. Likewise `IsEvenLeviParameter.adjoint` has level
`evenLevel c true`, and `IsEvenLeviParameter.adjoint_apply` gives
`evenDualMatrix` with the residual special orthogonal matrix. This
includes a residual split plane. Both cocycles have trivial diagram
action. Membership in the dual Levi follows from the corresponding
standard matrix embedding and its weight support.

The two `adjoint_bounded` theorems prove compact closure in the ambient
general linear group. They use the entry bounds for the embedded
homomorphisms from `IsBCLeviParameter.ambient` and
`IsEvenLeviParameter.ambient`. In `IsBoundedParameter.compact`, the
bound applies also to the inverse matrix by evaluation at the inverse
Weil element. The pairs of a matrix and its inverse therefore lie in
a compact product of closed matrix boxes. The embedding of units as
such pairs is closed, so its preimage of that compact product is
compact and contains the closure of the image.
