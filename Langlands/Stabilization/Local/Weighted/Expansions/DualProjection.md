# Projecting a distribution to a coset

`DualProjectionStatement` isolates the Fourier argument in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, III.2.4(1), p. 328. It applies to a continuous homomorphism $q:H\to D$ into a second countable totally disconnected locally compact Hausdorff abelian group with dual Haar measures $\mu,\nu$ as in `IsDualHaar`.

Let $f$ be a locally constant compactly supported complex function on the topological group $H$ and $\delta$ a complex linear functional on these functions. Let $K\subset D$ be a compact open subgroup. For each $x\in K$ suppose there is a lift $z\in H$ such that $L_z f=f$ and $\delta(L_z\varphi)=\delta(\varphi)$ for every test $\varphi$, with $L_z\varphi(h)=\varphi(z^{-1}h)$.

The weighted tests $W_\kappa(h)=\kappa(q(h))f(h)$ and the restrictions by zero $P_d(h)=\mathbf 1_K(q(h)d^{-1})f(h)$ belong to the same test space. For every $d\in D$ the integral is absolutely convergent and satisfies
$$
\int_{\widehat D}\delta(W_\kappa)\kappa(d)^{-1}\,d\nu(\kappa)
 = \mu(K)^{-1}\delta(P_d).
$$
The lift condition confines the integrand to $K^\perp$. Only finitely many cosets in $D/K$ meet the image of the support of $f$, so this assertion requires no continuity of $\delta$. For the character formula one must further supply the lifts and evaluate the cutoff trace using compatible Haar measures on the groups.
