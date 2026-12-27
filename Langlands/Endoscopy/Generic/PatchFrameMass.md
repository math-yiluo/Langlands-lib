# The frame mass determined by a normalized nilpotent patch

`PatchFrameMassStatement` compares two normalizations of the same quotient orbital distribution. Work over a complete ultrametric nonarchimedean local field $F$ of characteristic zero. Let $Y$ and $B$ be finite dimensional normed spaces over $F$ with additive Haar measures $dy$ and $db$. A topological group $G$ with two-sided Haar measure $\mu$ acts on $Y$. All these measures use Borel structures.

Fix an orbit term $N$ at $x$, an open partial homeomorphism $e$ from $Y$ to $G$ taking zero to one, a linear embedding $i$ inducing the topology into a finite dimensional complete normed algebra, and a monoid homomorphism $\rho$ from $G$ to the algebra. On the chart source $\rho(e(z))=\exp(i(z))$. Assume $i(x)$ nilpotent, $i(gx)=\rho(g)i(x)\rho(g^{-1})$, and $i(dz)=[i(x),i(z)]$ for a linear endomorphism $d$ of $Y$. The orbit map has a local section taking $x$ to one and continuous there.

Let $L,P$ be compact open additive subgroups of $Y$ satisfying $d^{-1}(sP)=sL+\ker d$ for every nonzero scalar $s$. Take $t_n\in F^\times$ tending to zero with $\mu(e(t_n L))=dy(t_n L)$ eventually. Assume the `OrbitPatch` normalization of `N.integral` for $x+t_n P$ with exponent $\dim_F(\operatorname{im}d)$ and radii `dilationRadius` of $t_n$.

For each injective continuous linear $C:B\to Y$ with image $\ker d$, any coefficient $r$ satisfying `N.FrameMass e C db r` must satisfy
$$r=\frac{dy(L)}{db(C^{-1}L)}.$$

This comparison comes from measuring the orbit patch using the exponential of $t_n L$. It identifies the normalization used in the compact tests with the lattice ratio entering the discriminant calculation in `Tempered.DiscriminantMassStatement`. Existence of a frame mass and the patch normalization are separate hypotheses.
