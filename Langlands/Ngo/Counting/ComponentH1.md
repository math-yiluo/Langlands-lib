# Continuous first cohomology and geometric components

In *Le lemme fondamental pour les algèbres de Lie*, §8.1.4, p. 137,
Ngô uses Lang's theorem to identify the first cohomology of a finite type
commutative group with that of its group of geometric components. In
§§8.1.11–12, p. 139, torsion in the coinvariants enters for groups with
infinitely many components. `Langlands.Ngo.Counting.ComponentH1Statement`
formulates the projection comparison in the locally finite type setting.

Let $k$ be a finite field, $G$ a commutative group scheme locally of
finite type over $k$, $P=G(\bar k)$ and $B=P/G^0(\bar k)$. The quotient
model `componentGroup` of $B$ is related to connected components by
`Langlands.GroupScheme.GaloisPoint.PointComponentsStatement`. Write
$c:P\to B$ for the quotient homomorphism. The statement gives an action
of the absolute Galois group on $B$ making $c$ equivariant, smoothness of
both discrete representations, and a representation morphism $f$ with
underlying map $c$ in additive notation. It asserts that the induced map
`coeffMap f 1` on continuous cohomology is an isomorphism.

Write $\sigma$ for geometric Frobenius. The statement also gives an
isomorphism from $H^1(k,B)$ to the torsion subgroup of
$B_\sigma=B/\{b\sigma(b)^{-1}\}$. It sends the image of each class $[z]$
from $H^1(k,P)$ to the class of $c(z(\sigma))$. In finite type $B$ is
finite, so this torsion subgroup is the full group of coinvariants.

The reason this formulation works without a finite generation hypothesis
is that surjectivity of $c$ lets one lift each change of representative
in $B_\sigma$ to $P$. Any residual element of the kernel is a Frobenius
coboundary by Lang's theorem on $G^0$. Thus the projection identifies the
full coinvariants and hence their torsion subgroups. Evaluation on
geometric Frobenius commutes with the projection of cocycles.
