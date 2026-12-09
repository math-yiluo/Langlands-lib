# The ample line bundle of an endomorphism graph

For an endomorphism \(f\) of a scheme \(X\) and a line bundle \(L\) on \(X\),
`LineBundle.graphBundle f L` is \(f^*L\otimes L\). Under the identification
of the graph with \(X\), this is the restriction of the external tensor
product of \(L\) with itself. `LineBundle.graphBundleTensorPowIso` combines
the pullback comparison for tensor powers with the distributivity of a
tensor power over the tensor product of two line bundles.

`LineBundle.graphBundle_isAmple` adapts the section argument of `ampleTensor`.
At a point \(x\), choose sections of positive powers of \(L\) generating at
\(x\) and \(f(x)\), with affine generation opens. Raising each section to the
other power gives sections of a common power with the same generation opens.
Pull back the second section and tensor it with the first. Its generation open
is the intersection of the first affine open with the generation open of the
pulled-back section. `affineGenerationLocusIntersection` makes this
intersection affine, and it contains \(x\). The quasi-compactness required in
`LineBundle.IsAmple` comes from the ampleness of \(L\).
