# The split central scalar of the Harris similitude group

`harrisSplitCentralScalar` takes a real unit \(r\) to \((rI,r^2)\).
It is a central homomorphism, so its image belongs to the stabilizer
of the defining complex homomorphism. The image of \(r>0\) is the
positive split central factor.

An element of `harrisKInfinity` commutes with the signature matrix
\(J\) at the distinguished place. Its similitude relation at that
place is therefore \(aa^*=\nu I\). Lean derives this equation by
commuting \(a\) past \(J\) and using \(J^2=1\). The real part of any
diagonal entry of \(aa^*\) is a sum of squares. When \(n>0\) this
implies that the nonzero multiplier is positive.
`harrisAbsMultiplierRoot` is the character \(\sqrt{|\nu|}\), whose
square is \(\nu\) on the stabilizer. Normalizing a stabilizer element
by the inverse of the central scalar of this root gives
`harrisKInfinityUnitaryProjection` in \(K_c\).

The tangent to the central path \(r\mapsto(rI,r^2)\) at \(r=1\) is
`harrisSplitCentralLieGenerator`, with coordinates \((2,I)\).
`harrisUnitaryLieProjection` removes the corresponding central
component, giving \(X-\frac c2 I\) in the norm-one Lie algebra.

These are computations in the matrix realization of the
archimedean similitude group and stabilizer of Harris–Taylor,
*The Geometry and Cohomology of Some Simple Shimura Varieties*,
§I.6–I.7 and §III.1, printed p. 92.
