# Invariant sheets at good regular elements

For a group homomorphism $\pi:E\to G$, `IsInvariantSheet π U` says that $U$ is clopen, invariant under conjugation, and projects injectively. All points of a sheet are good. Indeed, a conjugate with the same projection is still in the sheet, so must coincide with the original point.

The theorem `exists_invariantSheet` gives such neighborhoods for good lifts of regular semisimple matrices in a locally split central extension by roots of unity over a characteristic-zero nonarchimedean local field, in positive matrix rank. This is a geometric consequence of the principal windows of `KPCoverPrincipalWindow`, used to separate classes by invariant tests.

First, a matrix with separable characteristic polynomial acts semisimply on column vectors by Cayley–Hamilton. The semisimplicity of its conjugation on the endomorphism algebra transfers to the matrix algebra. Thus the exponential chart and semisimple slice construction give a principal window through the chosen lift $s$.

In the saturation of this window, any point above $\pi(s)$ is conjugate to a slice point. Applying the transporter condition to the parameter of that point and the zero parameter forces the projected conjugator to centralize $\pi(s)$. The displacement then vanishes, and goodness of $s$ makes the conjugator fix $s$ upstairs. This proves uniqueness in that one fiber. Finally remove the points whose translate by any nonidentity kernel element still belongs to the saturation. Finiteness and centrality of the kernel preserve clopenness and conjugation invariance, and the remaining set contains $s$ and projects injectively.
