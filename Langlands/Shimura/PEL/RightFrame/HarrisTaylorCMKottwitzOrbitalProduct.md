# Product orbital measures for the Harris quotient

The test on a rational orbit in Kottwitz (1992), §4, equation (4.1),
has a real factor on \(G_1\) and a finite adelic factor. The real factor
uses the positive scalar of the rational representative to restore its
real multiplier. `kottwitzOrbitProductMeasure` transports the product of
the two orbital quotient measures to the quotient by the actual
centralizer. `orbitalIntegral_kottwitzOrbitProductMeasure` expresses
the orbital integral of `orbitTest` as the product of the two orbital
integrals with these measures.

`kottwitzCentralizerProductMeasure` transports the product of the
centralizer measures through the same coordinates.
`kottwitzOrbitProductMeasure_isCompatible` gives the Weil identity for
the transported measures when the factor quotient measures are
compatible and the ambient measure is the pushforward of the ambient
product. Its proof specializes the general product formula to the
identity automorphisms of the groups.
