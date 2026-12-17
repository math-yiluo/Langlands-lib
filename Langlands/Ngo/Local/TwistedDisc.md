# Twisted endoscopic transfer on the disc

Ngô §3.11, pp. 54–55, specializes the homomorphism of §2.5.1 to the
parameter on the disc. `Cameral.HasTransfer` specifies such a homomorphism
in twisted cameral coordinates. For centralizers identified with the root
models, `TorsorDatum.IsTransfer.onCentralizers` constructs this input from
the twisted transfer statement.

`atParameter_eq` identifies specialization with `Loop.parameterMap`.
`generic_isIso` uses the naturality of specialization on the punctured
disc and the transfer criterion there. The hypothesis on the ambient
parameter is regular semisimplicity at the generic point. `discExtension`
uses the same naturality for a change of coefficient field.

For smooth affine commutative groups, `discKernel` gives a smooth kernel
over the residue field. `residueKernel` applies the jet quotient rank
formula to establish finiteness of the Lie colength. It obtains the
Picard sequence, the kernel on Weil restriction, the geometric product
and the dimension over the ground field as the Lie colength multiplied
by the residue degree. Identifying this colength with the order of a
local equation of the endoscopic divisor requires a further comparison.

`extendedDiscKernel` presents the pulled back group as a kernel for
transfer at the extended parameter. `discKernelProduct` gives the
geometric product with precisely these choices of factors, one for each
residue embedding. This follows by extending the positive loop quotient
and applying the embedding product formula for Weil restriction.
