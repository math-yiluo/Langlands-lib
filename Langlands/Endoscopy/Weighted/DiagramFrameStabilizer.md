# Full Lie centralizers in a transported diagram orbit

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, pp. 152–153, uses rational conjugacy classes in a stable Lie class for each inner twist and compares the classes for a Levi and its ambient group. This module constructs a finite indexing of the classes **in the neutral group**, with the central summand still present. It applies before any choice of an integral model at the new point. It makes no assertion of existence of a rational vector in every twist.

## Transport of regularity

Let $H,J$ be smooth affine closed subgroups of an affine group $M$ over a characteristic zero field $F$. Over an algebraically closed extension $K$ suppose that $v$ conjugates the image of $H(K)$ to that of $J(K)$, and takes $Z$ in the ambient Lie algebra to the image of a rational vector $x$ in $\operatorname{Lie}J$. Suppose that the stabilizer of $Z$ in the image of $H(K)$ is the image of a maximal torus $T$ of $H$ defined over $F$.

`DiagramFrameOrbit.centralizer_range` identifies the image in $M(K)$ of the full Lie centralizer of $x$ with the conjugate of the image of $T(K)$. Indeed, the differential of the closed immersion of $J$ is injective and intertwines the adjoint actions. Testing the equation for a point of $J$ thus amounts to testing whether its conjugate by $v^{-1}$ fixes $Z$.

`DiagramFrameOrbit.regular` takes the closed representative $C$ of the Lie centralizer. Cartier smoothness in characteristic zero applies to $C$. Equality of geometric point images for smooth closed subgroups gives two isomorphisms over $K$, from $H_K$ to $J_K$ and from $T_K$ to $C_K$. Cancelling the inclusion into $M_K$ shows that they intertwine the inclusions. Commutativity descends faithfully flatly, and maximality follows by base change and reflection of maximal tori. In particular the argument identifies the entire centralizer, including any possible components.

## Application to the diagram

For `Parameter.regularAt`, a point $g$ of the rebased group carries $x$ to the frame vector at $y$. If $d$ is its image, the required conjugator is $d^{-1}y$. The neutral subgroup is unchanged by conjugation by $d^{-1}$. The original torus and its stabilizer equation come from the residual twist and the logarithmic parameter.

Given a rational member $x$ of `orbitAt`, `classIndices` and `classAt` use the stable orbit quotient and its rational endpoints based at $x$. The theorem `classAt_spec` identifies this stable class by `orbitAt_iff` and applies `regularLieRepresentatives` over the separable closure. Thus the indexing type is finite and its points cover the orbit with precisely one representative per rational conjugacy class.
