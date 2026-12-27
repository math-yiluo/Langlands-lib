# Planar charts from a complex root homomorphism

This supplies the matrix factorization and coordinates needed by `ArchimedeanWallComplexLine`, starting from a `RootMap` over $\mathbb C$. The argument uses the two opposite unipotent subgroups in the same-Levi integral of AGIKMS Appendix A.6.

Write $r=\sqrt{1+|z|^2}$, $a(r)=\operatorname{diag}(r,r^{-1})$ and
$$k(z)=r^{-1}\begin{pmatrix}1&z\\-\bar z&1\end{pmatrix}.$$
For lower and upper unipotents $l,u$ with the indicated off-diagonal entry, the two inverse representatives factor as
$$l(\bar z)^{-1}=k(z)a(r)u(-z/r^2),\qquad
u(-z)^{-1}=k(z)a(r^{-1})l(\bar z/r^2).$$
Both identities follow by matrix multiplication and $r^2=1+z\bar z$. The inclusion of $SU(2)$ into $SL_2(\mathbb C)$ followed by the root homomorphism takes values in the maximal compact subgroup.

`RootMap.complexSource` and `RootMap.complexTarget` transport the identities and use the positive diagonal law in the two chambers. They assume the respective half-sum evaluations equal two. Their quotient measures are the images of [`ComplexTate.measure`](../../LocalFactor/Archimedean/ComplexTateZeta.md), twice planar Lebesgue measure, under the lower and negative upper root coordinates. Precomposing the lower coordinate with conjugation preserves the measure because conjugation is a real linear isometry.
