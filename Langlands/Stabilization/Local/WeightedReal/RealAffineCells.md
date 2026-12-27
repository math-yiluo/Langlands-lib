# Finite sign covers of real affine points

Let $A$ be a finitely generated commutative real algebra and $F$ a finite
subset of $A$. Give $X=\operatorname{Hom}_{\mathbb R\text{-alg}}(A,\mathbb R)$
the topology of pointwise convergence. `RealAffineCellsStatement` asserts that
$X$ admits a finite cover by preconnected subsets on each of which every
$f\in F$ has constant sign, including zero as a separate sign. The subsets
need not be disjoint or open. No compactness of $X$ is assumed.

This is a consequence of the quasi-monic shear and cylindrical adjacency
results in `Langlands.Topology.SemialgebraicTriangulation`. Pass to a finite
polynomial presentation and include generators of the defining ideal in the
sign conditions. Cylindrical decomposition in the ambient space then restricts
to a finite cover of its real zero set.

The application to the induced measure in Arthur, *The local behaviour of
weighted orbital integrals*, pp. 255–256, (6.6) and Corollary 6.2, is to take
$X$ to be a real unipotent radical. For example, prescribing the signs of
minors keeps ranks constant on each piece. An orbit label that is locally
constant on each piece takes only finitely many values. The local constancy
requires a separate conjugacy argument.
