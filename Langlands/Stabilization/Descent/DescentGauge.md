# Correcting a lift of the relative torus class

`DescentGaugeStatement` treats the passage from the class equation to (9) and (10) of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.6.9, pp. 864–865, and records two differential identities used on p. 866.

`D` is a complex with trivial leftmost group, so `D.H0` uses pairs with a degree-one component and a degree-zero component. In the intended application `S`, `T` and `U` in `Presentation` model the geometric adelic points of the covering torus, the ambient torus and the image of $1-\theta$. The map `n` has ambient value $t/\theta(t)$. The maps `proj` and `out` pass to the relative point groups. The kernel of `proj` models the geometric points over $\bar F$. `rational` and `Z` specify respectively the ambient torus points and central points over $\bar F$. Here these subgroup names refer to the ground of the adelic quotient, without imposing Galois invariance.

The hypotheses give equivariance and compatibility with the complex differential, liftability through `proj`, locally constant orbit maps, a description of the kernel of `out` by the twisted image of `rational`, and the decomposition of such torus points into covering and central factors. The cycles $x,y$ are represented by $(V,t)$ and $(\beta,1)$, with locally constant lifted cochains. In the application the latter represents the first image.

Equality of the classes is equivalent to existence of a lift $a$ for which $V'(\sigma)=V(\sigma)\sigma(a)^{-1}a$ agrees with $\beta(\sigma)$ modulo the kernel of `proj`, and $t/n(\pi(a))$ belongs to the kernel of `out`. The reverse implication is the direct boundary calculation. Under the same equality the lift can be chosen with $t/n(\pi(a))=n(z)^{-1}$ for $z\in Z$, giving ambient value $\theta(z)/z$. The cochain $A=\beta/V'$ takes values in the kernel of `proj`. So does $\partial\beta$, and $\partial A=\partial\beta/\partial V$.

This is a statement about the lifted cochains and their relative complex. Identification of the tori, quotient maps and representatives for a given group, and the later inner twisting and rational descent steps, are separate.
