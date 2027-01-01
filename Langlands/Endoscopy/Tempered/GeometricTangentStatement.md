# Stable Lie classes in a faithful geometric representation

Let \(G\) be an affine group scheme locally of finite type over a field
\(F\) of characteristic zero, and let \(K\) be an algebraic closure of
\(F\). Choose a matrix representation \(\rho\) of \(H=G_K\) whose
underlying morphism is a monomorphism. For \(x\in\operatorname{Lie}(G)(F)\)
write \(X(x)=d\rho(x_K)\) and for \(g\in H(K)\) write \(M(g)=\rho(g)\).

`Langlands.Endoscopy.Tempered.GeometricTangentStatement` asserts that
\(y\) belongs to `LieKernel.stable G K x` precisely when
\[
 M(g)X(x)=X(y)M(g)
\]
for some \(g\in H(K)\). If \(x\) also satisfies `LieKernel.Regular G x`,
then \(X(x)\) is semisimple. Any two elements of the image of
\(d\rho\) on \(\operatorname{Lie}(H)(K)\) commuting with \(X(x)\)
commute with each other.

Here regularity includes a nonzero Lie discriminant and representation
of the full Lie-element centralizer by a maximal torus. The restriction
to the tangent image is important for the classical isometry groups.
This comparison is derived for the invariant fibers of orbital slices
in the local character expansion of AGIKMS, Appendix D.4, pp. 188–189.
Identification of the point and tangent images in each matrix model is
a separate input.
