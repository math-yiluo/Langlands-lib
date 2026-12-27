# Reductivity of the connected twisted centralizer

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.5, p. 9 and I.3.3, p. 60, take the connected centralizer of
a semisimple element in the twisted dual space as the complex dual group
of an endoscopic group. The matrix element can lie outside the ambient
dual group. `TwistedCentralizerStatement` extends the matrix criterion in
`Langlands.Stabilization.Coefficient.SemisimpleCentralizerStatement` to
this situation.

For a subgroup $H$ of $\mathrm{GL}_n(\mathbb C)$, `NoNormalUnipotents`
means that the only normal subgroup all of whose elements are unipotent
is trivial. No closedness or connectedness restriction is imposed on the
normal subgroup. First, any subgroup stable under conjugate transpose has
this property.

Suppose now that $H$ is Zariski closed in the general linear group,
connected in the classical topology and satisfies `NoNormalUnipotents`.
Let $s$ be a semisimple invertible matrix with $sHs^{-1}\subseteq H$.
Let $C$ be the classical identity component of the centralizer of $s$ in
$H$. Then $C$ is Zariski closed and satisfies `NoNormalUnipotents`.
Moreover, a single matrix $c$ makes both $cHc^{-1}$ and $cCc^{-1}$ stable
under conjugate transpose. The predicate `SelfAdjointAfter` expresses
this stability for each group. It is the conjugate transpose condition
on the kernel in `MatrixLGroup.IsReductiveModel` after changing basis.
