# The pullback torus for the geometric invariant with a z-pair

`AuxiliaryTorusStatement` concerns geometric points in characteristic zero. Given an `AuxiliaryTorus`, every pair $(t,y)$ with $N(t)=p(y)$ determines a unique point of the pullback, and projection to the first coordinate is surjective. The lifted twist is bijective, acts by the original twist on the first coordinate, preserves the second coordinate and fixes the kernel pointwise. Its difference factors through the first projection by a Galois-equivariant homomorphism. For Galois-fixed second coordinate the differential equation for a geometric lift carries over to the pullback.

Here $p:H_1\to H$ belongs to an actual z-extension `z`. The data include a torus morphism $N:T\to T_H$ to a maximal torus in $H$, surjective on geometric points with kernel $(1-\theta)T$, and a maximal torus $T_{H_1}$ with geometric points exactly the preimage of $T_H$. In the formula for the pair, $y$ can be any geometric point of $H_1$, and $N(t)$ is viewed in $H$. This is a construction for a given norm with these properties. It does not produce a norm from an endoscopic datum.

`AuxiliaryTorus.fiber` is the subgroup of $T\times T_{H_1}$ satisfying the displayed equality, with the componentwise Galois action. `base` and `up` take values in $T$ and $H_1$, respectively. On geometric points `oneSub` sends $t$ to $(t/\theta(t),1)$, `diff` precomposes it with the cover map $\pi$, and `twist` divides each point by `oneSub` of its first coordinate. If $x=(t,y)$ and $\sigma y=y$, the final assertion takes $(1-\theta)\pi(v)=t/\sigma(t)$ to `diff` of $v$ equal to $x/\sigma(x)$.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.4 pp. 42–43 for the pullback torus, its automorphism and the lifted differential equation.
