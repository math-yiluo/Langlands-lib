# Local conjugation coordinates on the Lie algebra

For \(X\) in the Lie algebra, `lieAlgebraConjugationSlice` sends
\((U,V)\) to \(\operatorname{Ad}(\exp(-U))(X+V)\), where \(U\) ranges over
the image of \(\operatorname{ad} X\) and \(V\) over its kernel. If the
image and the kernel are complementary, the slice defines local
coordinates at \(X\). Wallach uses this transversality to find a Lie
regular element centralizing a semisimple \(X\) in *Real Reductive
Groups I* (1988), §2.3.1(2), printed p. 56.

The proof calculates the derivative in the ambient algebra from
\(\exp(-U)(X+V)\exp(U)\) and projects to the Lie algebra. The derivative
at the origin is \((U,V)\mapsto [X,U]+V\), which is invertible by
`rangeKerSliceEquiv` when the range and the kernel are complementary.
The inverse function theorem gives the open chart.
