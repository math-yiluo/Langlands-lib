# Compact test integrals and the outside fixed space

For a continuous unitary action `π` of the adelic KP cover on a complex Hilbert
space, `π.compactOperator k hk hK` is the bounded operator

\[
 x\longmapsto\int_{\widetilde G(\mathbb A)} k(g)\,\pi(g)x\,dg.
\]

Here `hk` and `hK` give continuity and compact support of the scalar test and
`dg` is `coverHaarMeasure` for the KP projection. The definition specializes
`integratedIsometricAction`. Compactness here refers to the support of the test.

The purpose is to obtain the fixed space hypothesis for the induced trace
formulas directly from a restricted tensor. `compactOperator_outside` assumes
uniform levels outside a finite set, local factors transforming by the inverse
coefficient character, and the exact `kpTraceTailUnit` at each finite place
outside the set. The range then lies in the space fixed by `outsideLift`.

* `kpTraceTailUnit_mul` proves left invariance under the lifted level. When the
  projection is integral, split off the central coefficient, commute it past
  the multiplier, and evaluate the unit on two level elements. When the
  projection is outside the integral subgroup, both values vanish.
* `IsUniformOutside.tail_mul` lifts an adelic element through `coverMap` and
  uses the restricted tensor formula there. A single level element changes
  only its own coordinate, where the preceding invariance applies.
* `compactOperator_fixed` moves the bounded action through the Bochner
  integral and applies left invariance of Haar measure. Applying this at each
  outside place gives the claim by `fixed_outsideLift`.
