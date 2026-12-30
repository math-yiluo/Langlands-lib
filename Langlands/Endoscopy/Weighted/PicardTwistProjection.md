# From the local Picard quotient to the completed torus

Let $T$ be a torus over a nonarchimedean local field $F$, let $L$ be the completed maximal unramified extension, and let $\tau$ be induced by a lift of geometric Frobenius. Write $R=T(L)$ and $t$ for the action of $\tau$ on $R$. The theorem `completed_torus_twists` gives an isomorphism

$$
 R/\{x/t(x)\mid x\in R\}\;\simeq\;X_*(T)_{\operatorname{Gal}(F^{\rm sep}/F)}.
$$

The formula in `TorusTwistComparison` characterizes the compatibility used here. Suppose the value of a point $a$ is forced to be $z$ for every comparison with a quotient satisfying `AgreesOnTransporters` and `IsTwistCharacterComparison`. Then the displayed isomorphism sends the class of $a$ to $z$. The right hand side is written multiplicatively in Lean. The assertion does not require uniqueness of the comparison on the whole group.

## Proof

First consider a surjective equivariant homomorphism $\phi:(R,t)\to(P,s)$ of commutative groups. Suppose that for every $k\in\ker\phi$ one can solve $k t(b)=b$ in $R$. If $\phi(a)=p/s(p)$, lift $p$ to $d$. Then $k=a/(d/t(d))$ lies in the kernel. A solution gives $a=bd/t(bd)$. Equivariance proves the reverse inclusion of kernels. The first isomorphism theorem gives `twistProjection`, which sends the class of $a$ to that of $\phi(a)$.

Apply this result to the Picard quotient for the neutral part of a bounded model of $T$. Its kernel is the integral subgroup. The neutral model is smooth with connected special fibre, so `completedLang` at the first power supplies a solution in this subgroup. This gives `picard_twistProjection`. The model also has geometrically connected fibres, so `completedOrbitClass` supplies the comparison on its Picard quotient with both compatibilities. Compose the two isomorphisms and apply the assumed formula to this particular comparison. This argument is the passage from integral Lang descent to the cocharacter description of defects in the local counting construction.
