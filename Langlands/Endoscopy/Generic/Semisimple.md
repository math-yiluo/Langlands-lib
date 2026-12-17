# Semisimple lifts of component classes

The proof in Appendix D.3 of Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin, *Local intertwining relations and co-tempered A-packets*,
arXiv:2410.13504v3, p. 183, uses an endoscopic datum for each nonidentity
component class in Theorem D.1.2 (p. 180). `SemisimpleStatement` isolates
the choice of representative for this construction.

`MatrixLGroup.Algebraic` requires the dual group $D$ to be Zariski
closed relative to the ambient complex general linear group. An
invertible matrix belongs to $D$ if it satisfies every polynomial
equation in matrix entries which holds throughout $D$. In this
formulation the polynomials need no inverse determinant variable since
the matrices under consideration are already invertible.

Let $C$ be the centralizer of the parameter in $D$. For the component
presentation of `Generic.Parameter`, every class in
$C/(C^\circ(C\cap Z(D)))$ has a representative in $C$ acting
semisimply on the defining complex vector space. This includes the
identity class. The underlying Jordan decomposition argument uses the
fact that the unipotent part of any element of an algebraic matrix group
over $\mathbb C$ lies in the identity component. Centralizing the
parameter imposes further polynomial equations on the same matrices.
