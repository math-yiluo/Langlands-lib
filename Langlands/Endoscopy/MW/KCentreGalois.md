# Equivariance of the common twisted centre

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.1.11, p. 16, identify the twisted centres of the components of a real K-space equivariantly for the Galois action of I.1.2, p. 4. `KCentreGaloisStatement` expresses this comparison using a rational origin on each component and the geometric centre in any `ComponentPin`.

For each chosen pinning, there is a unique action `CentreAction` of $\Gamma_{\mathbb R}$ induced by the corrected Galois maps. Let $A$ and $B$ be these actions in components $i$ and $j$. If $c$ is an equivalence from the centre of $j$ to the centre of $i$ induced by the frame comparison as in `CarriesCentre`, then
$$
c(B(\sigma)x)= A(\sigma)c(x).
$$
The same $c$ restricts to an equivalence between the sets of fixed points, which may be empty. This last assertion is the consequence of equivariance and bijectivity for fixed points. The quantification allows $i=j$ with independently chosen pinnings. Existence and coherence of the underlying comparisons are the subject of `KCentreStatement`.
