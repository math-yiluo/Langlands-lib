# Dimension of a regular orbital row

`Langlands.Endoscopy.Tempered.RegularDimensionStatement` gives the
exponent used for the absolute discriminant in `OrdinaryDilationStatement`
and `FactorDilationStatement`. This is a derived dimension calculation for
the homogeneity argument of AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, Appendix D.3–D.4.

Let \(G\) be a smooth affine group scheme over a field \(F\). Let \(K\)
be an algebraically closed extension with a split pinning \(p\) of
\(G_K\). In particular the pinning includes connected reductivity of
\(G_K\). Write \(N\) for the number of roots and \(r\) for the rank over
\(\mathbb Z\) of the cocharacter lattice of the pinned torus.

The statement asserts \(\dim_F\mathfrak g=N+r\). For every
\(x\in\mathfrak g(F)\) satisfying `LieKernel.Regular`, it also asserts

\[
  \dim_F\ker(\operatorname{ad}x)=r,\qquad
  \dim_F(\mathfrak g/\ker(\operatorname{ad}x))=N.
\]

Here regularity includes nonvanishing of the Lie discriminant and
representability of the element centralizer by a maximal torus.
The last dimension is `KernelRows.orbitDim G x`. The count \(N\)
includes both signs of each root. It is consequently the exponent
for a square dilation of the square root of the absolute discriminant.
