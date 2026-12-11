# Prime-local points on the Harris trait model

The map `traitModelPoint` sends a prime-local point of a level scheme with
source the geometric residue point to a point on the base-changed trait
model. It is the pullback lift of the prime-local point and the map from the
geometric residue point to the trait. The pullback equations prove
compatibility with maps of level schemes and precomposition by arithmetic
Frobenius.

On the geometric residue spectrum, the local geometric Frobenius action
followed by the spectrum map of arithmetic Frobenius is the identity. The
Lean proof uses the opposite order of composition under `Spec` and the
inverse pair in the local Galois action on the residue closure.

For a fixed point of a geometric special-fibre correspondence,
`traitModelPoint_fixedPointHomEquiv` identifies the trait-model point
obtained from the associated prime-local point with the projection of
the fixed point to the trait model. The two maps agree after each
projection of the pullback. This is the base-change comparison for the
fixed-point description at the start of Kottwitz's count, *Points on Some
Shimura Varieties over Finite Fields*, JAMS 5 (1992), §16, pp. 429–430.
