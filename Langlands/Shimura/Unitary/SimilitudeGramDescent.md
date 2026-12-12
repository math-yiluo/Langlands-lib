# Gram descent for similitude cocycles

For a finite-dimensional algebra with involution over an infinite field and a
finite Galois coefficient extension, `SimilitudeGramDescent` records an ambient
unit primitive, a multiplier primitive and a descended symmetric unit for a
cocycle of the similitude group. Hilbert 90 applies to both coordinates. If
the primitives are \(p\) and \(a\), the similitude equation makes
\(p^{-1}\sigma(p^{-1})a\) Galois invariant. Fixed-unit descent supplies its
symmetric antecedent in the base algebra.

`exists_similitudeGramDescent_of_primitives` starts with prescribed
coboundary primitives for the unit and multiplier coordinates and descends
their Gram unit. If that unit has the form \(x\sigma(x)c\) over the base field,
`SimilitudeGramDescent.isTrivial_of_gram_factor` combines \(x,c\) with the
primitives \(p,a\) to give a similitude primitive with coordinates \(px,a/c\).
The descended factors are fixed by Galois, so the two coboundary coordinates
are preserved.

`SimilitudeGramDescent.gramAt_of_trivialPullback` works over a characteristic-zero
field extending the base field. Triviality on the full base-changed cover
supplies a similitude primitive over a common finite Galois extension. Its
ratio with the ambient primitives is fixed under the relative Galois action.
Descent of this ratio in the two coordinates expresses the Gram unit over
the target field as a scalar multiple of \(x\sigma(x)\).
