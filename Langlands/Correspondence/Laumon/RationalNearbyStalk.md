# Continuity of a nearby stalk from an integral model

`isContinuousFiniteModelStalk_nearbyStalk_of_model` compares the nearby
stalks of a complex `K₀`, its first scalar extension and a rational complex
`K` isomorphic to its two-step scalar extension. The point is equipped with
compatible maps of its residue ring for the arithmetic Galois action.
The theorem assumes finite generation, spanning by the integral image,
openness of the orbit congruence classes on the integral stalk, and the
rational stalk action laws. The composite scalar map is required to send
integral scalars to constants of norm at most one.

The nearby comparison at each scalar change is equivariant by
`nearbyCyclesCoefficientNaturality`. The second comparison is followed by
nearby cycles on the chart pullback of the model isomorphism. It is also
equivariant by naturality of the nearby action in `nearbyStalkGalois`.
The general criterion `isContinuousFiniteModelStalk_of_coefficientChangeStalk`
applies to these comparisons.

`isOpen_nearbyStalk_integral` obtains the open orbit congruence classes at
exponent `m` from the discrete continuity statement at that exponent.
`nearbyCyclesReduction` gives invertibility of the comparison and
`nearbyCyclesCoefficientNaturality` gives its equivariance. The general
reduction lemma of `RationalPointStalkModel` then applies.
