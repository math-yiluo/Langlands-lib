# Local conjugation coordinates on the Lie algebra

For \(X\) in the Lie algebra, `lieAlgebraConjugationSlice` sends
\((U,V)\) to \(\operatorname{Ad}(\exp(-U))(X+V)\), where \(U\) ranges over
the image of \(\operatorname{ad} X\) and \(V\) over its kernel. If the
image and the kernel are complementary, the slice defines local
coordinates at \(X\). This transversality is used for the conjugacy of
Cartan subalgebras in Wallach, *Real Reductive Groups I* (1988), §2.3,
pp. 56–57.

The proof calculates the derivative in the ambient algebra from
\(\exp(-U)(X+V)\exp(U)\) and projects to the Lie algebra. The derivative
at the origin is \((U,V)\mapsto [X,U]+V\), which is invertible by
`rangeKerSliceEquiv` when the range and the kernel are complementary.
The inverse function theorem gives the open chart.
