# Existence of normalized self-intertwiners

Let \(\chi\) be a unitary unramified character and \(w\) an element of its Weyl stabilizer.
The theorem `unramifiedUniformSelfIntertwinerExistence` gives an endomorphism of
\(I(\chi)\) that is uniformly normalized for \(w\) and fixes every standard spherical vector.
Uniform normalization includes `IsNormalizedSelfIntertwiner` as its first conjunct.
Thus `unramifiedNormalizedSelfIntertwinerExistence_of_uniform` retains that conjunct and
the fixed-vector property for the same endomorphism. Applying this reduction gives
`unramifiedNormalizedSelfIntertwinerExistence`.

The normalization comes from Casselman, *The unramified principal series of p-adic groups I.
The spherical function*, Theorem 3.1, printed p. 397. On the convergence cone, dividing the
intertwining integral by its spherical scalar gives the normalized operator. Keys,
*Reducibility of unramified unitary principal series and class-1 representations*, §2,
printed p. 398, describes continuation to unitary characters. The uniform existence theorem
supplies this limiting operator in the compact picture.
