# The finite group scheme of a Dieudonné module

`boundedSpectrum` takes a finite commutative and cocommutative Hopf algebra
whose convolution points in its own algebra are killed by a power of $p$.
It packages its spectrum as a finite commutative group scheme of $p$-power
exponent. Finiteness, flatness and local finite presentation follow from
`algSpec_finiteLocallyFree` over the field. To check the exponent, forget
endomorphisms to points over the spectrum itself. This is injective and
additive when the point group is written additively. Under
`Spec.mapMulEquiv`, the required identity follows from the convolution
power hypothesis.

For a finite Dieudonné module, `conv_killed` supplies this hypothesis for
its point algebra. This gives `pointScheme`. Full faithfulness of the Hopf
spectrum functor lifts `hopfSpecIso` to a coordinate isomorphism, giving
the bialgebra equivalence `pointCoordinates` from the constructed algebra
to the coordinates chosen for the resulting group scheme.
