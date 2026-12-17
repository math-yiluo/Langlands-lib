# Trace normalization on split orders

For an adjoint involution τ at a symmetric unit a and a real basis β of the
original skew space, `frameLineWeight` is the square root of the absolute
trace Gram determinant on the τ-skew space in the basis obtained by left
multiplication by the inverse of a.

`frameLineWeight_mul_eq` compares two such lines in a finite dimensional
simple rational algebra. The finite Haar measures must be trace compatible
at a common stable order Λ for the original involution. Each weighted
lattice uses the same positive integer M, is even, and gives a full stable
split order for its own involution. Take β to be the real basis induced by
one integral basis of the skew lattice of Λ.

The proof applies `similitudeCongruenceVolumeOrderIndependence` separately
to pass from Λ to each split order. At positive levels N divisible by all
three thresholds, the two trace-normalized squared volumes agree.
`IsEvenFrameLattice.abs_traceGramDet` factors both discriminants into the
respective squared line weights and the same positive number
N² dim(B) ((NM)²)ᵐ, where m is the skew dimension. Cancelling this finite
factor and using injectivity of squaring on the extended nonnegative reals
gives equality of the finite congruence masses multiplied by their line
weights.
