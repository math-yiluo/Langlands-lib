# Square dilation with two ordered target factors

`Langlands.Endoscopy.Tempered.FactorDilationStatement` supplies the
simultaneous rescaling hypothesis in `PacketNeighborhoodsStatement` for
rows from the Lie comparison in ordered product coordinates. It is a
derived step in the homogeneity argument of AGIKMS, Appendix D.3–D.4
(arXiv 2410.13504v3, pp. 183–184 and 188–189).

Use affine group schemes locally of finite type over a nonarchimedean
local field \(F\) of characteristic zero, with algebraic closure \(K\).
Let \(D\) be ordinary Lie transfer data from \(G\) to \(H\), and choose a
continuous \(F\)-linear equivalence
\(e:\mathfrak h\to\mathfrak h_1\times\mathfrak h_2\).
For an ordinary row \(r\) over \(y\), `KernelRows.FactorIndex K D e`
retains \(r\) and a pair of finite rational transversals of the stable
classes of \((e y)_1,(e y)_2\) in the two factors. All choices are
allowed. `factorLeft` and `factorRight` use those respective lists with
coefficient one before the absolute discriminant is inserted.

Assume both projected points are regular at each ordinary row. The first
conclusion is that forgetting the two transversals is surjective.

For the second conclusion use three kernels for the same additive
character, one on \(G\) and one on each factor. Assume convergence,
regularity of every listed representative, coherence of the centralizer
measures, and constant regular orbit dimensions \(d,d_1,d_2\) on the
three groups. Assume `KernelRows.Homogeneous D`, which asserts stability
of the row set and invariance of the residual transfer factor under square
dilation.

For every enlarged index and \(a\in F^\times\), there is one enlarged
index over \(a^2 y\) realizing `OrbitRow.Rescales` on all three measured
rows. Thus the representatives scale by \(a^2\) with unchanged quotient
measures and weight multipliers \(|a|^d,|a|^{d_1},|a|^{d_2}\). Choosing
the transversals as part of the index permits literal equality of the
scaled points after reindexing. Comparison of the product distribution
with the row on \(H\) requires further compatibility of \(e\) with
orbital integrals.
