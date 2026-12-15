# An initial polarization for a good model over a DVR

`InitialPolarization` records a dual witness and an integral polarization for
an abelian scheme. Its map gives a rational polarization with denominator
one. The operation `pull` uses the induced dual witness and the polarization
base change law of the given prerequisites. Thus successive pullbacks keep
track of the maps into the chosen dual schemes.

`InitialPolarization.ofDvr` supplies such data for an abelian scheme over a
discrete valuation ring. The dual witness exists over the affine base by
`DualWitness.ofQuasiSeparated`. On the generic fibre `fieldAmpleExistence`
supplies an ample line bundle, whose Mumford map is a polarization by
`lineBundleMumford_isPolarization_overField`. Apply
`extendDvrPolarizationDouble` to obtain a polarization on the given model.
The construction can serve as the starting form for CM averaging. It
requires no prescribed adjoint relation on the starting polarization.
