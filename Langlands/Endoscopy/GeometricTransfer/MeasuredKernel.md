# Supported transfer with dual Haar lines

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.5.7(1)–(5), pp. 133–135, give the decomposition in terms of distributions
tensored with dual measure lines. I.5.8, pp. 136–138, uses fixed Haar measures.
Here `MeasuredFamily` uses the dual line for the group downstairs at each
elliptic coordinate. The coefficient spaces are the distributions on the
[local orbital quotients](LocalParameters.md) supported on the given fibers.

`familyCoord` applies the isomorphism `distCoord` at each datum.
`supportedTransfer` applies this isomorphism, takes the sum of supported
transposes, and returns to the tensor product on the source.
`supportedTransfer_pairing` proves that its contraction against a measured
test equals the sum of the contractions against the corresponding
[measured transfers of the test](MeasuredTransfer.md).
`supportedTransfer_surjective` obtains a preimage in coordinates by
injectivity of the matching map and then inverts `familyCoord`.

For each [equation](Equations.md), `relationMap` takes a supported form
tensored with the dual Haar line of the group of that equation, applies
its coordinate isomorphism and the transpose of the equation, and returns
to the measured family. Thus the three kinds of maps are

* induction from an irrelevant Levi,
* induction at a relevant occurrence after projection to noninvariants,
* the difference of two inductions for a common pair after projection to
  invariants.

The last two use the complementary [averaging projections](Averaging.md)
on the entire supported space. Their images give the prescribed summands
because the automorphism action preserves that space. The two occurrences
of the common pair can be in the same elliptic datum.

`measuredPack` is the injective map into the elliptic dual obtained by
following `familyCoord` with `pack`. `map_relation_range` identifies the
image of each range under that injection. Applying the injection also
identifies the transfer kernel with the kernel in fixed coordinates.
`supportedTransfer_kernel` then uses [the supported kernel
formula](SupportedSum.md) and injectivity to prove equality with the sum
of the ranges **in the measured family space**.

This calculation requires the nonarchimedean parameter data, a finite
set of parameters in a zero-dimensional Hausdorff space, and the matching
map. The kernel computation uses its simultaneous image equality and
finite automorphism images and equation type. The realization of those
parameters as the semisimple support sets in I.5.7 is a separate input.
