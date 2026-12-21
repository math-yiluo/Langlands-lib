# Relative densities for filtered matrix Lie algebras

`Langlands.Endoscopy.Tempered.FilteredDensityStatement` works over a
nonarchimedean local field $F$ of characteristic zero. Let $L$ be a matrix
Lie subalgebra on which the trace of the product is nondegenerate. Fix
$h\in L$ whose integer eigenspaces $W_j$ span the vector space. Write
$L_k$ for `weightStep W L k`, the subspace raising the filtration by at
least $k$. Use the induced matrix topologies.

Suppose $x\in L_2$ and that for every positive integer $d$, each $z\in L$
with $[h,z]=dz$ is $[x,y]$ for some $y\in L$ with $[h,y]=(d-2)y$. Then
every element of $L_2$ is a commutator $[x,y]$ with $y\in L_0$.

Furthermore `HasConjugationDensity` holds for $L_{-1},L_0,L_2$ at $x$.
There is a continuous nonnegative weight $w$ on $L_2$ with $w(x)>0$ such
that for any invertible matrix inducing linear automorphisms $A,S,T$ of
these three spaces by conjugation, respectively,
$$
 |\det S|_F\, w(z)=|\det T|_F\,w(Tz) \qquad(z\in L_2).
$$
The absolute value uses additive Haar scaling.

This criterion combines trace duality for the weight filtration with the
density obtained from two bilinear forms. Its intended application is to
nilpotent terms in the setting of Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix
D.4, pp. 188–189.
