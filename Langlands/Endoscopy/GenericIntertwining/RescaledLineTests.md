# Changes of measure in compact adjoint tests

`SameLeviFamily.rescale c J` multiplies the entry from \(P\) to \(Q\) by
the nonnegative real \(c(P,Q)\), viewed as a complex scalar. The multipliers
are independent of the parameter and may differ in the two directions.
This is a change of measure for the integrals in `SameLeviFamily.RealizesOn`.
It lets one use adjunction for a convenient pair of quotient measures in
the `CompactTesting.AdjointTests` of `AdjointTests.lean`.

## Meromorphic families

`MeromorphicOn.rescale` keeps each denominator and the flat sections of the
finite expansion. It multiplies each analytic coefficient by the corresponding
constant. `RealizesOn.rescale` uses the same open convergence sets and the same
integrands. The measure scaling formula for the intertwining integral gives
the scaled entry for \(c(P,Q)\xi_{P,Q}\).
`LeviParabolic.FlatPicture.operator_rescale` moves the scalar through the
inverse linear identification of the output fiber.

## Adjoint tests

Suppose \(A'=aA\), \(B'=bB\), with \(a,b\geq 0\), and the embeddings
\(i,j\) give the adjunction identity for \(A',B'\). Then
\[
 \langle \sqrt a\,j(Ax),\sqrt a\,j(y)\rangle
 =\langle j(A'x),j(y)\rangle
 =\langle i(x),i(B'y)\rangle
 =\langle \sqrt b\,i(x),\sqrt b\,i(By)\rangle .
\]
`CompactTesting.scaleTest.inner` follows from sesquilinearity and reality of
the square root. `AdjointTests.unscale` applies this identity at each test
point, preserving the norm comparison for the same scalar functions. For
positive scales `scaleTest.injective` preserves injectivity by cancellation.

These identities are elementary consequences of the compact model and the
scaling formula in `StandardIntertwiningMeasure`. They leave the composition
comparison for the original operators as a separate hypothesis. In particular
the argument requires no reciprocal relation between the two multipliers.
