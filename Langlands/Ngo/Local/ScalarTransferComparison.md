# Transfer along an arc after extending the ground field

Let \(d\) be a point of the endoscopic characteristic base over
\(L[[t]]\), defined using the invariants over \(k\). In the setting
of Ngô §3.11 we want to work over \(L\) with the invariants over \(L\)
as well. This requires changing the coordinates on both groups in the
transfer diagram.

`ambientScalarRoot` applies `Cameral.parameterScalarRoot` to the composite
parameter. The compatibility of the two ring maps follows from
`Cameral.parameter_transfer` and `extendArc_apply`. On the endoscopic side
one uses `Cameral.arcScalarRoot`. By `Cameral.arcScalarRoot_transfer`
these isomorphisms respect the restriction map. Thus `scalar_transfer`
changes a square expressed over \(k\) into a square expressed over \(L\).

Suppose a given coefficient extension of a disc morphism has this
formula in its root coordinates. `splitExtension` identifies it with
`endoscopicTransfer` for the extended arc and the specified split
models. The latter has the same formula by `arcRootIso_transfer`.
The split groups pulled back to the disc are affine by base change,
so `PointSquare.transport` gives the comparison of group schemes.
