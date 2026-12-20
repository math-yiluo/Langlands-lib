# Ambient rational isometries and the two adelic factors

`planeTensorEquiv` distributes scalar extension over the finite diagonal
block and the two isotropic coordinates. The pairing `extendedFrameBilinear`
is bilinear over the base ring. On vectors $s\otimes v,t\otimes w$ its
extension has value $st\otimes Q(v,w)$, where $Q$ is `extendedFramePair`.

`extendPlaneIsometry` conjugates the scalar extension of a rational linear
automorphism by `planeTensorEquiv`. Applying `extendedFrameTensor_ext` in
each argument reduces preservation of the pairing to the pure tensor
formula. The same extensionality proves the homomorphism laws.
`planeIsometryDiagonal` pairs the real and finite adelic extensions.
The map is injective because tensoring a vector by the real unit is
injective on each coordinate.

`adelicPlaneInclusion` forgets the two stabilizer conditions. The theorem
`comap_planeIsometryDiagonal` identifies the preimage of the rational
diagonal with `planeDiagonal` from `HermitianAdelicPlane`. Indeed, fixing
the plane vector over the reals implies fixing the rational vector by
injectivity. Conversely, `IsPlaneExtension` characterizes the action of
`extendPlaneIsometry` on each factor, since the pure tensors determine
that action.
