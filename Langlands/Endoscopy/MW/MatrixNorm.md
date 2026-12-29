# A geometric norm for a matrix datum

`MatrixNormStatement` realizes the morphism of tori in Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.1.5, p. 9, in the matrix coordinates of a `MatrixChart`. The base field
has characteristic zero. The datum $D$ is given in that chart. The
second group comes with geometric pinning data and a closed realization
$S$ of its complex dual whose image is $D$'s endoscopic dual.

Write $R$ for the ambient representation, $z$ for its twist matrix and
$j_G,j_H$ for the original two dual torus embeddings. The restriction of
a realization to its pinned torus is `realizedTorus`. The first conclusion
gives a `MatrixNorm` with a point $x$ of the ambient dual, a torus point
$s$, and an `AlignedNorm` for the tori realized by
$R\circ\operatorname{Int}(x)$ and $S$. The ambient torus in these new
coordinates is the centralizer of the endoscopic torus in the ambient
dual. For $g=R(x)^{-1}$ the coordinate equation is
$$
 g\tilde s g^{-1}=j_G(s)z.
$$
The aligned norm includes the geometric norm chart and its integral
comparison with the dual torus inclusion.

For any such `MatrixNorm`, if both original embeddings admit the dual
splittings of `TransferFactor.IsDualSplitting`, the second conclusion
gives a `TwistedTransferFactor.DualChart` for this same geometric norm.
Its embeddings, conjugator and torus point are exactly $j_G,j_H,g,s$.
Both conclusions use an `EndoscopicDatum`, whose `split` field requires
that the extension admit a continuous homomorphic section. The first
conclusion requires no choice of section and neither additional
`IsDualSplitting` hypothesis. Galois equivariance of the class correspondence is a separate
question.
