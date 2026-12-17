# Detecting the inverse above the root hyperplanes

`LocalLift` is an auxiliary property for the reverse inclusion in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 2.4.7.
For each \(C\)-algebra \(B\), an injection \(B\to U\) of invariant-ring
algebras with \(D\) invertible in \(U\), and a root point \(a\) over
\(B\), every source point over \(U\) mapping to the restriction of
\(a\) must come from a source point over \(B\). This property is designed
to test individual denominators of affine coordinates.

This is the reduction to the individual hyperplanes for the cameral
factorization. Put \(R=k[\mathfrak t]^W\), \(S=k[\mathfrak t]\), and
write \(D\) for the product of the roots in the invariant ring. Given a
comparison invertible away from \(D\) and landing in the root subgroup,
`factor_iso_of_walls` uses the affine flat presentations of both functors
and the flatness of \(S\) over \(R\). It asks for one flat \(S\)-algebra
\(C_i\) per root, detecting divisibility by that root in \(S\).
`LocalLift` requires that over any \(C_i\)-algebra the inverse image of a
root point across an injective map inverting \(D\) extend to the original
algebra.

Use `factor_iso_of_extension` to work with a flat \(R\)-algebra \(A\)
and its localization \(T=A[1/D]\). For a point of the source over \(T\)
whose comparison extends to a root point over \(A\), consider any coordinate
expressed as \(r/D^n\). Tensor \(A\to T\) with \(C_i\) over \(R\). This
is still an injection since \(C_i\) is flat over \(R\) by transitivity.
Naturality in the tensor square allows `LocalLift` to apply. Hence
`numerator` gives divisibility of \(1\otimes r\) by \(D^n\) in
\(C_i\otimes_R A\). Now `discriminant_dvd` and `flat_dvd` give the same
divisibility in \(A\), so `lift_away` extends the point.
