# Scalar extension of pairings from perfect tensors

`extendPairingTensor` uses the distributivity of scalar extension over tensor
products and the chosen scalar comparison in each factor. A functional extends
by tensoring its linear map with the base algebra and applying the scalar
multiplication isomorphism. Its value on the image of an original vector is
the image of the original value.

`tensorContraction_extendPairingTensor` follows by checking elementary tensors.
For perfect tensors, injectivity of contraction identifies the extended inverse
functional with the inverse functional of the extended tensor. This gives
`inverseTensorPairing_baseChange` when the transport maps on the second factors
commute with scalar extension. This algebra applies to the Poincaré pairing and
its base change in Lan, *Arithmetic compactifications of PEL-type Shimura
varieties*, 14 March 2021 revision, printed pp. 156–157.
