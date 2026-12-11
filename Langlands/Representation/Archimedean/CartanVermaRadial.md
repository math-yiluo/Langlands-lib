# Central differentiation of a regular Cartan expansion

Let \(b\) act on a Cartan weight basis by scalars \(a_i\), with the fixed
letters in the Cartan subalgebra. The complexified tangent identification
of a translated abelian slice turns each Cartan letter into a constant
directional derivative on the slice.

Suppose the restriction of a locally conjugation-invariant function to
that slice is a finite sum of geometric exponentials. Its Cartan word
values at \(b\) are the corresponding sums of the complex word
polynomials, by `SmoothGeometricWord` and `RightEnvelopingSlice`.
Conjugation invariance gives the twisted cyclic identity at \(b\), using
`HarishChandraRadialConjugationTrace`. The finite expansion theorem of
`CartanVermaSpectrum` then evaluates any central derivative at \(b\) by
multiplying each term by the central scalar of its highest-weight Verma
module.
