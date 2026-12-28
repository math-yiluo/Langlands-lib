# Independent square dilations of two matching pairs

Fix an `OrdinaryContext` over a characteristic-zero nonarchimedean local
field \(F\) with algebraic closure \(K\). Write \(R(y,x;y',x';v)\) for
`KernelRows.RelativeAt`. This means that there are diagrams for the two
pairs and witnesses for the relative transfer value \(v\) in
`OrdinaryContext.RelativeValue`. This convention omits the absolute
discriminants, which enter the orbital integrals separately.

`RelativeDilationStatement` first asserts that for \(a,b\in F^\times\),
\[
 R(a^2y,a^2x;b^2y',b^2x';v)
 \quad\Longleftrightarrow\quad R(y,x;y',x';v).
\]
In particular this includes pairs for which there is no diagram. It does
not require a choice of absolute transfer factor.

The second assertion assumes `LieKernel.RelativeValueUniqueStatement`,
connected reductivity of \(G,S,H\) and
[`C.CarriesRoots`](../LieKernel/OrdinaryRoots.md). The root and coroot
condition allows uniqueness to be applied to the given context \(C\).
If the ordinary kernel data \(D\)
satisfy `OrdinaryGeometry` for the given context, then `KernelRows.Homogeneous`
holds. In other words, the rows are closed under square dilation and for
every row \(y\) and every \(x\),
\[
   D.\Delta(a^2 y,a^2 x)=D.\Delta(y,x).
\]
This is a reduction of the homogeneity needed for square dilation in
the Lie algebra character expansion of AGIKMS, Appendix D.3–D.4. It
leaves the absolute normalization free, since the geometric hypothesis
controls ratios of nonzero values.
