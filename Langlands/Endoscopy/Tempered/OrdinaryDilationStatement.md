# Square dilation of the ordinary Lie comparison

`Langlands.Endoscopy.Tempered.OrdinaryDilationStatement` is a derived
step for the homogeneity argument of AGIKMS, Appendix D.3 and D.4
(arXiv 2410.13504v3, pp. 183–184 and 188–189). It concerns regular
semisimple orbital rows used in matching tests before a nilpotent limit.

Let \(G,H\) be affine group schemes locally of finite type over a
nonarchimedean local field \(F\). Use a field extension \(K/F\) for
geometric conjugacy. For ordinary Lie transfer data \(D\), a row \(r\)
consists of \(y\) in the specified row set, a rational transversal of
the source image of \(y\), and one of the points geometrically conjugate
to \(y\) over \(K\) on the target. Use the two Lie kernels with a common
additive character. Assume convergence, regularity of the representatives
in all rows, and coherence of centralizer Haar measures on both groups.

For \(x\) in the Lie algebra \(\mathfrak g\), `KernelRows.orbitDim` is
\(\dim_F(\mathfrak g/\ker(\operatorname{ad} x))\).
Assume it is constant on the regular set of each group, with values
\(d,d'\) respectively. `KernelRows.Homogeneous` requires that for each
\(y\) in the row set and \(a\in F^\times\), \(a^2y\) belongs to the row
set and
\[
  D.\Delta(a^2y,a^2x)=D.\Delta(y,x)
\]
for all \(x\), including those outside the image. This is the coefficient
before multiplication by the square root of the absolute discriminant.

For every row \(r\) and \(a\), the conclusion supplies **one** row
\(r'\) over \(a^2y\) for which the source and target rows of `KernelRows`
satisfy `OrbitRow.Rescales` at \(a\) with exponents \(d,d'\). Thus the
bijections of terms scale the points by \(a^2\), preserve the stabilizer
quotient measures and multiply the weights by \(|a|^d\) and \(|a|^{d'}\),
respectively. The statement leaves the residual factor identity and
constant dimensions for particular endoscopic data as hypotheses.
