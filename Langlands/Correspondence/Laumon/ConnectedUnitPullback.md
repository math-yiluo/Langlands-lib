# Detection of a relative class on a rational fibre

For a separated finite-type scheme \(X\) over \(k\), the rational
coefficient unit in the bounded constructible category is the regular
coefficient module placed in degree zero. The degree-zero functor and the
bounded constructible inclusion are fully faithful, so an endomorphism of
this unit is induced by a unique endomorphism of the regular module.
Naturality of the degree-zero comparison for exact pullback identifies
pullback of these endomorphisms with restriction of the module
endomorphisms. Endomorphisms of a monoidal unit commute, so the conjugation
calculation gives the same endomorphism through the monoidal unit
comparison.

The regular-module restriction is computed by `endValue_restrictEnd`.
Under the description of global sections as locally finite functions,
restriction is precomposition with the underlying map of schemes. These
functions are constant on a preconnected scheme. One rational point
therefore detects equality of unit endomorphisms on such an \(X\).

For a proper map \(p:X\to Y\) and a class
\(\gamma:\mathbf 1_X\to Rp^!\mathbf 1_Y\), `relativeFibreSection` is its
exceptional base change to the fibre over a \(k\)-rational point of \(Y\).
The result is a Borel–Moore section because the exceptional pullback of
the unit from \(\operatorname{Spec} k\) is the dualizing complex. By
`map_relativeIntegral` and `relativeIntegral_toPoint`, the integral of
this section is the pullback of the relative integral of \(\gamma\).
For a proper universal homeomorphism, the proper unit class is
invertible by topological invariance. The integral on the base then
determines the relative class by transposition, and the integral in
one rational fibre already determines this endomorphism on a
preconnected base.
